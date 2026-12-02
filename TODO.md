> @amp Fix the setup action in its own pull request, as #836 proposes

- [x] Reproduce #836 on a real apt: a timeout that fires while dpkg configures leaves a state the retry cannot leave
- [WIP] @T-0729b388-2026-12-02 08:26 The setup action downloads Graphviz under the timeout and lets dpkg install it with no clock on it
- [WIP] @T-0729b388-2026-12-02 08:26 The paper workflow's LaTeX step, the same shape at 600 s, the same way
- [WIP] @T-0729b388-2026-12-02 08:26 A test in .github/tests that runs both steps on stubs: nothing that runs dpkg is under timeout, and a failed download is retried after an update
- [WIP] @T-0729b388-2026-12-02 08:29 A project changelog fragment; actionlint, pflake8 .github and .github/tests pass
