# Protected ALI receipts under UTF-8 installation paths

[Issue #538](https://github.com/berkeleynerd/silver/issues/538) addresses L11
of [review #532](https://github.com/berkeleynerd/silver/issues/532).
These Linux x86-64 observations are from 2026-12-14. Each installation
used its own freshly generated compiler configuration, Alire settings,
Image overlay and Silver binaries. The tools were Alire 2.1.1,
GNAT and GNATprove 16.1.0, and the Alire GPRbuild 26.0.1 package
(executable banner 26.0.0). The locale was `C.UTF-8`. Managed commands
reserved two workers with affinity 4–5 and a 65,536 KiB stack. The
application driver itself selects one tool worker.

## Reproduction before the change

At [e6743ccba0](https://github.com/berkeleynerd/silver/tree/e6743ccba0)
the ASCII and `café` installations both bootstrapped and built in runs
`20261214T151540-b1c6a848120b` and `20261214T151625-d84084b5c4cd`. Run
`20261214T151702-285033e16b76` invoked each real compiler on the same
[protected counter](../../../../samples/protected_counter/main.adb)
and the three original `integrated_getter` sources from the
[report fixture](../../protected-call-reports-511-20261211/cases.json).
Each invocation ran GNATprove on fresh snapshots. No report was supplied
by the fixture. The existing [quoted command test](../../../../tests/test_silver.py)
replaces the external tool and therefore does not exercise this producer behavior.

Both installations proved all 69 counter checks and all 70 getter checks.
The ASCII installation ran both programs successfully. Under `café`
the native reader failed with status 3 and reported incomplete protected-call
evidence before publishing either executable. The independent audit
of the getter reports raised `UnicodeDecodeError` while decoding the ALI.
An ASCII installation reading the counter from a UTF-8 source directory
succeeded. The ordinary [null program](../../../../samples/null.adb) ran
successfully under `café`.

The project, Ravenscar configuration, three application files and six
library files matched byte for byte across installations. Each phase-one
ALI matched its final copy. Comparing both pairs across installations
showed changes only in dependency timestamps and the absolute configuration
path. For the counter the only non-ASCII bytes were `c3 a9` in
`D …/café/.silver/linux-x86_64/program-a1NwSV/ravenscar.adc`, on line 72 of
`main~1.ali` (zero-based byte offsets 2300–2301) and line 52 of
`metering~1.ali` (1226–1227). The [earlier ASCII capture](../cases/mailbox-production-io/proof/main~1.ali#L72)
also has this absolute dependency.

## Reader rule

The [SPARK reader](../../../../src/silver_protected_report_evidence.adb)
and [Python audit](../../../../scripts/check_evidence.py) retain exact
phase equality and reject NUL. The native reader separately rejects any
nonnegative read result above 255. The ALI uses LF for row boundaries
and space, HT and CR between fields. Only a header dependency (`D`) whose
second field starts with `/` or `"/` permits high bytes after that prefix
through the end of the row. This covers spaces in an installation path.
Neither prefix can begin the selected package's physical spec filename,
so that row supplies no specification checksum or call evidence. The
exception ends at LF. The selected dependency, unit, version and graph
records still require ASCII. No source grammar or author pathname rule
changed.

## Focused verification

Run `20261214T152008-7514cfac7d17` selected the complete
`Silver_Protected_Report_Evidence.Read_Unit` body and its existing contract.
The final-policy invocation used a fresh focused workspace,
`--timeout=60 --memlimit=4000` and two workers. The retained standalone
entity passed nine initialization flow checks and seven proof checks
(five preconditions and two range checks, including the byte conversion).
The formal domain, callers and callee contracts did not change.

```sh
ulimit -s 65536
taskset -c 4-5 python3 scripts/dev.py prove --task '#538' --jobs 2 \
  --resource-reason "host's eight-CPU allocation" \
  --subprogram silver_protected_report_evidence.adb:371
```

## Regression controls

The [report tests](../../../../tests/test_protected_reports.py) passed all
44 methods in run `20261214T152310-003845e73829` with
`python3 scripts/dev.py test --task '#538' --jobs 2 -- -p test_protected_reports.py`.
The new cases exercise the native reader and independent audit on matching
copies with ASCII, UTF-8, quoted and unquoted spaces and opaque bytes
(including `85`, `a0` and `ff`). Rejection controls cover different path
bytes between phases, NUL, a high byte in a relative pathname and in unit,
version and graph rows, and vertical tab used as a graph field separator.
After an absolute dependency followed by LF, a high byte in an otherwise
opaque timestamp of the selected spec also fails both readers.

## Real installation checks

The builds used `python3 scripts/bootstrap.py` followed by
`python3 scripts/dev.py build --task '#538' --jobs 2` in each root. The
two earlier installations reused their own tools and build objects after
the reader edit. The third installation built from scratch.

| Installation root | Managed build |
| --- | --- |
| ASCII | `20261214T152130-c1ae2e4c3e98` |
| `café` | `20261214T152200-0b1a73f3073e` |
| `coeur café` | `20261214T152229-8b381546fa6e` |

Managed tool run `20261214T152358-910ca4a955c5` invoked
`<root>/.silver/linux-x86_64/compiler/bin/silver run <source>/main.adb`
from the ASCII checkout, with an absolute source path. Each of the three
installations proved, built and ran both protected applications with
status 0. The counter printed `2` after 69 checks, and the getter printed
`0` after 70 checks. The independent getter audits each accepted six
units with 21 flow checks and 49 proof checks. The UTF-8 author-directory
and ordinary program controls also passed.

For both programs all three installations retained identical project,
configuration and source bytes, with byte-identical phase-one and final
ALIs for each unit. Across roots the ALIs differed only in the dependency
timestamps and the path to `ravenscar.adc`. GNAT emitted an unquoted
absolute path for `café` and a quoted path for `coeur café`. In the latter,
the non-ASCII bytes occur after a space, beyond the first path token.
The counter's Main and package configuration records again occurred on
lines 72 and 52. The high bytes remained `c3 a9`.

The build records and focused proof matched the reader and audit inputs
of local implementation commit `8eecfd962b`. These controls cover the
reported failure and reader behavior on Linux. This record excludes the
combined compiler audit, Lean source correspondence and native macOS
validation.
