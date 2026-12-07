"""Tests for what cancels a run of a workflow, or a job of one.

A concurrency group keeps one running and one pending run, and a newly
queued run cancels the pending one whatever ``cancel-in-progress`` says: a
workflow that lets every commit on main keep its run needs a group per
commit. One level down, ``fail-fast`` cancels the siblings of a job that
failed, which on main throws away the versions that were measuring the
commit.
"""

import ast
import json
import os
import pathlib
import re
import subprocess

import pytest
import yaml

GITHUB = pathlib.Path(__file__).resolve().parent.parent


class Context(dict):
    def __getattr__(self, name):
        value = self.get(name, {})
        return Context(value) if isinstance(value, dict) else value


def evaluate(expression, github):
    def value(match):
        code = match[1].replace("&&", " and ").replace("||", " or ")
        return str(eval(code, {
            "github": Context(github), "fromJSON": json.loads}))
    return re.sub(r"\$\{\{(.*?)\}\}", value, str(expression))


def versions(job, github):
    """The Pythons a job's matrix expands to, as the runner reads it."""
    return ast.literal_eval(
        evaluate(job["strategy"]["matrix"]["python-version"], github))


def push(sha):
    return {"workflow": "w", "event_name": "push", "ref": "refs/heads/main",
            "sha": sha, "event": {}}


def pull_request(sha):
    return {"workflow": "w", "event_name": "pull_request",
            "ref": "refs/pull/1/merge", "sha": sha,
            "event": {"pull_request": {"number": 1}}}


def dispatch(sha, run_id):
    return {"workflow": "w", "event_name": "workflow_dispatch", "sha": sha,
            "ref": "refs/heads/main", "run_id": run_id, "event": {}}


@pytest.fixture(
    params=["build", "benchmark", "lean", "proptest"])
def concurrency(request):
    with open(GITHUB / "workflows" / f"{request.param}.yml") as file:
        return yaml.safe_load(file)["concurrency"]


def test_every_push_to_main_has_a_group_of_its_own(concurrency):
    group = concurrency["group"]
    assert evaluate(group, push("a")) != evaluate(group, push("b"))
    assert evaluate(concurrency["cancel-in-progress"], push("a")) == "False"


def test_a_pull_request_supersedes_its_own_runs(concurrency):
    group = concurrency["group"]
    assert evaluate(group, pull_request("a")) == evaluate(
        group, pull_request("b"))
    assert evaluate(concurrency["cancel-in-progress"], pull_request("a"))\
        == "True"


def test_a_dispatched_proptest_run_never_cancels_a_push():
    """`proptest` is the only workflow on a dispatch, which fires on the
    commit a push already ran on."""
    with open(GITHUB / "workflows" / "proptest.yml") as file:
        group = yaml.safe_load(file)["concurrency"]["group"]
    assert evaluate(group, dispatch("a", 1)) != evaluate(group, push("a"))
    assert evaluate(group, dispatch("a", 1))\
        != evaluate(group, dispatch("a", 2))


@pytest.fixture
def build_jobs():
    with open(GITHUB / "workflows" / "build.yml") as file:
        return yaml.safe_load(file)["jobs"]


@pytest.fixture
def build_test(build_jobs):
    return build_jobs["test"]


def test_a_job_that_installs_graphviz_pins_its_image(build_jobs):
    """`ubuntu-latest` resolved to two images inside one run, and graphviz is
    not in the sources the Ubuntu 26.04 one ships, so a job that asks for it
    passed or failed by the image it landed on (#595)."""
    asks = [job for job in build_jobs.values() if any(
        str(step.get("with", {}).get("graphviz")).lower() == "true"
        for step in job["steps"])]
    assert len(asks) == 2
    assert all(job["runs-on"] != "ubuntu-latest" for job in asks)


def test_a_push_to_main_measures_every_python_of_its_matrix(build_test):
    """A job cancelled because a sibling failed is a version nothing
    measured, and `Test notebooks` runs on main and on no pull request: one
    red setup then leaves it run on none of them (#625). It costs nothing
    on a pull request, whose matrix is one version."""
    assert len(versions(build_test, push("a"))) > 1
    assert build_test["strategy"].get("fail-fast") is False
    assert versions(build_test, pull_request("a")) == ["3.14"]


@pytest.fixture
def proptest_job():
    with open(GITHUB / "workflows" / "proptest.yml") as file:
        return yaml.safe_load(file)["jobs"]["proptest"]


def test_proptest_pull_request_replays_db_and_compares_baseline(proptest_job):
    """Pull requests download both the example database and main's baseline
    report, pass `--proptest-baseline`, and never overwrite either artifact."""
    steps = {step.get("name"): step for step in proptest_job["steps"]}
    assert "if" not in steps["Download the example database"]
    assert "if" not in steps["Download the previous report"]
    assert "--proptest-baseline=baseline/proptest-report.json" in (
        steps["Run property tests"]["run"])
    assert steps["Download the example database"]["with"]["branch"] == "main"
    assert steps["Download the previous report"]["with"]["branch"] == "main"
    for upload in ("Upload the report", "Upload the example database"):
        assert "github.event_name != 'pull_request'" in steps[upload]["if"]
    checkout = proptest_job["steps"][0]
    assert checkout["with"]["fetch-depth"] == 0


def test_proptest_collect_changed_modules_step(proptest_job, tmp_path):
    """The `Collect changed modules` step records changed `discopy/` paths
    between base and head into `PROPTEST_CHANGED_MODULES`."""
    step = next(
        s for s in proptest_job["steps"]
        if s.get("name") == "Collect changed modules")
    assert step["shell"] == "bash"

    def git(*args):
        return subprocess.run(
            ["git", *args], cwd=tmp_path, check=True,
            capture_output=True, text=True).stdout.strip()

    git("init", "-b", "main")
    git("config", "user.email", "test@example.com")
    git("config", "user.name", "Test")
    (tmp_path / "discopy").mkdir()
    (tmp_path / "discopy" / "cat.py").write_text("x = 1\n")
    (tmp_path / "README.md").write_text("hi\n")
    git("add", ".")
    git("commit", "-m", "base")
    base = git("rev-parse", "HEAD")

    (tmp_path / "discopy" / "cat.py").write_text("x = 2\n")
    (tmp_path / "discopy" / "biproduct.py").write_text("y = 1\n")
    (tmp_path / "README.md").write_text("changed\n")
    git("add", ".")
    git("commit", "-m", "head")
    head = git("rev-parse", "HEAD")

    github_env = tmp_path / "github_env"
    github_env.write_text("")
    env = dict(os.environ, BASE_SHA=base, HEAD_SHA=head,
               GITHUB_ENV=str(github_env))
    subprocess.run(
        ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c",
         step["run"]],
        cwd=tmp_path, env=env, check=True)
    assert github_env.read_text().strip() == (
        "PROPTEST_CHANGED_MODULES=discopy/biproduct.py,discopy/cat.py")
