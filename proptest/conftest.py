"""
Hypothesis profiles, example databases and the run's own report for the
property suite, see the documentation of :mod:`discopy.testable` and of
:mod:`proptest.report`. The profiles are selected by
``HYPOTHESIS_PROFILE``: ``dev`` by default, ``fast`` to develop with —
one cell per declaration of a law plus every cell of any module named by
``PROPTEST_CHANGED_MODULES`` or ``--proptest-changed``, replaying the local
example database with fifty examples a cell, which a pull request runs —
``full`` for the small budget of ``main`` and ``explore`` for a large one to
search with locally.

Under ``CI`` a registered profile inherits Hypothesis's ``ci`` defaults,
``derandomize=True`` and hence ``database=None``, so both are explicit.
"""

import os
import pathlib
import re

import pytest
from hypothesis import HealthCheck, settings
from hypothesis.database import (
    DirectoryBasedExampleDatabase, GitHubArtifactDatabase,
    MultiplexedDatabase, ReadOnlyDatabase)

# The matrix checks the categories of every module imported, and `import
# discopy` leaves out optyx, which needs the extra of that name, and the
# pictures of diagrams.
import discopy.optyx  # noqa: F401  # pylint: disable=unused-import
import discopy.drawing.picture  # noqa: F401  # pylint: disable=unused-import
from discopy.testable import Axiom, Rule, Testable

from proptest.report import (
    DEFERRED, PASSED, SKIPPED, UNSETTLED, XFAILED, Cell, classify, dumps,
    loads, render)

LOCAL = DirectoryBasedExampleDatabase(".hypothesis/examples")
"""
The database every run writes to: on CI it is downloaded from the
previous run's artifact before the tests and uploaded after them.
"""

COMMON = dict(
    derandomize=False, database=LOCAL, deadline=None, print_blob=True,
    suppress_health_check=[
        HealthCheck.filter_too_much, HealthCheck.function_scoped_fixture])
"""
The settings every profile shares. The function-scoped fixture Hypothesis
warns about is :func:`drawn`, which counts what a cell drew across the whole
search and is meant to outlive one example.
"""


PROFILE = os.environ.get("HYPOTHESIS_PROFILE", "dev")

settings.register_profile("full", max_examples=20, **COMMON)
settings.register_profile("explore", max_examples=1000, **COMMON)
settings.register_profile("dev", max_examples=100, **COMMON)
settings.register_profile("fast", max_examples=50, **COMMON)
if PROFILE != "shared":
    settings.load_profile(PROFILE)


def module_for_path(path):
    """
    The ``discopy`` module a repository-relative path defines, or :obj:`None`
    for anything outside ``discopy/`` or not a Python source file.

    >>> module_for_path("discopy/biproduct.py")
    'discopy.biproduct'
    >>> module_for_path("discopy/closed/monoidal.py")
    'discopy.closed.monoidal'
    >>> module_for_path("discopy/feedback/__init__.py")
    'discopy.feedback'
    >>> module_for_path("test/cat.py")
    """
    parts = pathlib.PurePosixPath(path.strip().replace("\\", "/")).parts
    if len(parts) < 2 or parts[0] != "discopy"\
            or not parts[-1].endswith(".py"):
        return None
    stem = parts[-1].removesuffix(".py")
    names = parts[:-1] if stem == "__init__" else (*parts[:-1], stem)
    return ".".join(names)


def parse_changed_modules(raw):
    """
    The ``discopy`` modules named by comma- or whitespace-separated paths or
    dotted module names, ignoring anything outside ``discopy``.

    >>> sorted(parse_changed_modules(
    ...     "discopy/biproduct.py, discopy.cat test/cat.py"))
    ['discopy.biproduct', 'discopy.cat']
    """
    if not raw:
        return frozenset()
    entries = re.split(r"[\s,]+", raw) if isinstance(raw, str) else raw
    modules = set()
    for entry in entries:
        entry = entry.strip()
        if not entry:
            continue
        if "/" in entry or "\\" in entry or entry.endswith(".py"):
            if (module := module_for_path(entry)) is not None:
                modules.add(module)
        elif (entry == "discopy" or entry.startswith("discopy."))\
                and all(part.isidentifier() for part in entry.split(".")):
            modules.add(entry)
    return frozenset(modules)


def category_modules(category):
    """
    The modules a category belongs to: its own ``__module__`` and, for a
    subscripted :class:`~discopy.utils.NamedGeneric`, the modules of its
    subscript values recursively.
    """
    modules = {category.__module__}
    for value in getattr(category, "__values__", ()):
        if isinstance(value, type):
            modules.update(category_modules(value))
        else:
            modules.add(type(value).__module__)
    return frozenset(modules)


def partition_matrix(kind=Axiom, once=False, changed=frozenset()):
    """
    Split ``Testable.axiom_matrix(once=False, kind=kind)`` into ``(selected,
    omitted)``. Without ``once`` every cell is selected. With ``once`` the
    selected cells are the one-per-declaration representatives plus every
    cell whose category belongs to a module in ``changed``.
    """
    full = Testable.axiom_matrix(once=False, kind=kind)
    if not once:
        return full, []
    representatives = {repr(law) for law in Testable.axiom_matrix(True, kind)}
    chosen, omitted = [], []
    for law in full:
        keep = repr(law) in representatives or bool(
            changed and category_modules(law.category) & changed)
        (chosen if keep else omitted).append(law)
    return chosen, omitted


def static_cell(law):
    """
    The static status of a declaration omitted from a ``fast`` run: skipped
    if inapplicable, xfailed if declared broken, deferred otherwise.
    """
    if not law.applicable:
        return Cell(repr(law), SKIPPED)
    if law.broken:
        return Cell(repr(law), XFAILED)
    return Cell(repr(law), DEFERRED)


CHANGED = set(
    parse_changed_modules(os.environ.get("PROPTEST_CHANGED_MODULES")))
""" The modules whose categories run in full under ``fast``. """


def selected(kind=Axiom):
    """
    The declarations this run checks for ``kind``: the whole matrix unless
    ``PROFILE == "fast"``, in which case one cell per declaration plus every
    cell of any category in :data:`CHANGED`.
    """
    chosen, _ = partition_matrix(
        kind, once=PROFILE == "fast", changed=frozenset(CHANGED))
    return chosen


def omitted_cells(changed=None):
    """
    The static :class:`~proptest.report.Cell` entries for every axiom and
    rule omitted under ``fast``, so ``--proptest-baseline`` still catches
    dropped, newly inapplicable and newly broken cells across the full matrix
    without flagging intentionally deferred cells as gone.
    """
    modules = frozenset(CHANGED if changed is None else changed)
    return tuple(
        static_cell(law)
        for kind in (Axiom, Rule)
        for law in partition_matrix(kind, once=True, changed=modules)[1])


def artifact():
    """
    The example database CI uploads as a workflow artifact, on the repository
    that ``HYPOTHESIS_GITHUB_REPOSITORY`` names as ``owner/name``, which is
    ``discopy/discopy`` unless it is set.
    """
    owner, _, repo = os.environ.get(
        "HYPOTHESIS_GITHUB_REPOSITORY", "discopy/discopy").partition("/")
    return GitHubArtifactDatabase(owner, repo)


def pytest_configure(config):
    """
    Register the marker the report keys on, and the ``shared`` profile on
    demand.

    ``shared`` is the ``dev`` budget over the local database backed by
    :func:`artifact`, read-only, so that a developer with a ``GITHUB_TOKEN``
    replays what CI found without recording anything. Building the artifact
    database touches storage, which Hypothesis warns against at conftest
    import, so it happens only when the profile is asked for.
    """
    config.addinivalue_line(
        "markers", f"{CELL}: a cell of the property matrix, i.e. one law of "
        "one category, whose outcome and draws the report collects")
    raw = config.getoption("--proptest-changed")
    if raw is None:
        raw = os.environ.get("PROPTEST_CHANGED_MODULES")
    CHANGED.clear()
    CHANGED.update(parse_changed_modules(raw))
    if PROFILE == "shared":
        database = MultiplexedDatabase(LOCAL, ReadOnlyDatabase(artifact()))
        settings.register_profile(
            "shared", max_examples=100, **dict(COMMON, database=database))
        settings.load_profile("shared")


CELL = "cell"
"""
The marker every test of the matrix carries. The suite also holds unit tests
of its own reading of itself, and those are parametrised too, so the report
asks for the marker rather than taking any bracketed node id for a cell.
"""

CELLS = {}
"""
What this process has collected, keyed by cell. A worker under ``-n auto``
fills its own copy and the controller fills none of them, so the cells reach
the summary through the reports below rather than through this dictionary.
"""


@pytest.fixture
def drawn(record_property):
    """
    The distinct terms one cell draws, as a set the test adds to.

    Hypothesis sets a function-scoped fixture up once for the whole search
    rather than once per example, which is what this one wants: the count is
    over the cell, not over an example. It reaches the controller through
    ``record_property`` because a worker process is where it is collected and
    the summary is printed somewhere else.
    """
    terms = set()
    yield terms
    record_property(DISTINCT, len(terms))
    record_property(BUDGET, settings().max_examples)


DISTINCT, BUDGET = "proptest-distinct", "proptest-budget"
"""The names :func:`drawn` records its two numbers under."""


def cell_name(nodeid):
    """
    The name of the cell a node id belongs to, i.e. the parameter pytest
    prints in brackets, which ``test_axioms.cells`` and ``test_rules.cells``
    build out of the category and the law. A node with no parameter is not
    a cell and has no name.

    >>> cell_name("proptest/test_axioms.py::test_axiom[cat.Arrow.unitality]")
    'cat.Arrow.unitality'
    >>> cell_name("proptest/test_report.py::test_stopped")
    """
    _, bracket, parameter = nodeid.partition("[")
    return parameter[:-1] if bracket and parameter.endswith("]") else None


def pytest_addoption(parser):
    """ Where to write this run's report, and which one to compare against. """
    group = parser.getgroup("proptest")
    group.addoption(
        "--proptest-report", metavar="PATH", default=None,
        help="write this run's cell report to PATH, as JSON")
    group.addoption(
        "--proptest-baseline", metavar="PATH", default=None,
        help="compare this run against the report at PATH, naming the cells "
             "it checked and this run did not")
    group.addoption(
        "--proptest-changed", metavar="PATHS", default=None,
        help="comma- or whitespace-separated paths or discopy modules whose "
             "categories run in full under fast "
             "(defaults to PROPTEST_CHANGED_MODULES)")


def pytest_runtest_logreport(report):
    """
    Collect each cell's outcome and the two numbers :func:`drawn` recorded.

    A cell reports up to three phases: the one that settles it is the call,
    or whichever phase did not pass — a skip at setup, for the cells the
    matrix declares inapplicable. Teardown is where the properties arrive,
    so the numbers are merged into what is already there.

    Until a phase settles it the cell is :data:`~proptest.report.UNSETTLED`,
    not passing: a run interrupted between setup and call would otherwise
    report a cell whose body never ran as one that held on a distinct term
    per example, which is the defect this suite reports on.
    """
    if CELL not in report.keywords:
        return
    if (name := cell_name(report.nodeid)) is None:
        return
    known = CELLS.get(name, Cell(name, UNSETTLED))
    settled = report.when == "call" or report.outcome != PASSED
    properties = dict(report.user_properties)
    CELLS[name] = Cell(
        name,
        classify(report.outcome, hasattr(report, "wasxfail"))
        if settled else known.outcome,
        distinct=properties.get(DISTINCT, known.distinct),
        budget=properties.get(BUDGET, known.budget))


def pytest_terminal_summary(terminalreporter, config):
    """
    Print what the matrix checked, and write the report the next run reads
    as its baseline. A baseline that cannot be read is named and skipped: it
    is an artifact of an older run and must not fail the suite reading it.

    A run that collected no cell still reports, as long as it was asked for
    a baseline or a report: a matrix that collects nothing is the largest
    loss there is, and a section that disappears rather than saying so is
    the defect :mod:`proptest.report` exists to remove. With neither option
    and no cell there is nothing to say, which is a run of the suite's own
    unit tests alone.
    """
    cells = tuple(CELLS.values())
    baseline_path = config.getoption("--proptest-baseline")
    report_path = config.getoption("--proptest-report")
    if not (cells or baseline_path or report_path):
        return
    terminalreporter.section("what the matrix checked")
    baseline = None
    if baseline_path is not None:
        try:
            baseline = loads(pathlib.Path(baseline_path).read_text())
        except (OSError, ValueError) as error:
            baseline = ()
            terminalreporter.write_line(
                f"unreadable baseline {baseline_path}: {error}")
    omitted = (omitted_cells() if PROFILE == "fast" and cells
               and baseline else ())
    for line in render(cells, baseline, omitted=omitted):
        terminalreporter.write_line(line)
    if report_path is not None:
        destination = pathlib.Path(report_path)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(dumps(cells))
        terminalreporter.write_line(f"report written to {report_path}")
