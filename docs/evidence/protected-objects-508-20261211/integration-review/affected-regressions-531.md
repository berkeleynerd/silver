# Regression assignments for the reader and cache repairs

The [method inventory](applicability-531.json) maps each of 984 methods
in 70 modules to a successful Linux x86-64 run. It includes the
[staged Singleton work](https://github.com/berkeleynerd/silver/issues/515).
The [earlier regression review](regression-terminal-5cd946.md) and
[compiler budget](compiler-budget-513.md) describe the previous assignments
and limits. No pass from the failed 16 MiB suite is counted.

Managed run `20261213T222640-a37e71fad8b6` at
[006bd7af11](https://github.com/berkeleynerd/silver/tree/006bd7af11)
passed the 169 selected tests in 488.041 test seconds and 507.552 managed
seconds. All 3,291 captured inputs matched the validation workspace,
including the rebuilt compiler. The worker ran on CPU 0 with a 65,536 KiB
soft stack. The fixture root was under `/tmp`, outside the checkout.

The independent scope review identified both the platform command routing
test and its parent that re-runs the class through a symlinked temporary
directory. Both passed. The 99 reader-related tests include the platform
routes, protected calls, report auditing, output integrity, dense source,
protected manifest, integrated getter control and compiler source policy.
The other 70 cover 43 managed runner tests and 27 provenance tests. They
exercise default cache separation, source-only reuse and rejection of the
old cache location. These tests supplement the full native audit.

| Managed Linux run | Passed | Assigned |
| --- | ---: | ---: |
| `20261213T010956-99a115cc9db2`, full suite | 983 | 643 |
| `20261213T013232-3a09a7872581`, report and application controls | 180 | 27 |
| `20261213T013835-a2ad5be8e9e0`, shared package controls | 38 | 38 |
| `20261213T014220-3fe09c8f1c8a`, manifests | 2 | 1 |
| `20261213T053749-c4e1056b7dd5`, declaration readers | 12 | 12 |
| `20261213T140408-7e6ec15642ff`, compiler budget change | 153 | 82 |
| `20261213T154726-b77cd2645069`, Singleton render inputs | 12 | 12 |
| `20261213T222640-a37e71fad8b6`, reader and cache repairs | 169 | 169 |
| **Unique methods** | | **984** |

The 169 new results replace exactly 169 previous assignments, leaving
815 retained assignments. The manifest result for the three protected
applications is now from the repaired build. The ordinary manifest
retains its earlier result. The separate Rosetta selection ran on the
[prepared delta](https://github.com/berkeleynerd/silver/issues/515)
at local revision `6cd09582da` in 11.576 test seconds. The lead rehashed
all 3,284 inputs at that revision. Applicability to the delivered render
requires identity of its three rendering inputs and generated pages.
