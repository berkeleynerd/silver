# Application Effects assumptions for every callee

GNATprove registers the callee's Effects assumption for the caller's Effects
claim before adding the assumptions used to prove the absence of runtime errors
or a postcondition. The producer preserves the registered predicate when it
writes the report. At `a3a06a4276`, both application auditors enforce this rule
for runtime operations, owned subprograms and imported subprograms.
[Pinned producer](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-assumptions.adb#L142) · [Independent source review](../../../reviews/review-procedure-effects-496-a3a06a4276.md)

The Linux x86-64 rebuild `20261204T184313-20a94d758159` produced compiler
`dc177c6c4412e24b103e3e8904872dd0be16a8176580283f2703099e9746d6e7`.
Managed run `20261204T184334-c72e4d2f8494` captured that executable and passed
all 140 selected evidence and report test methods in 47.737 seconds of
unittest time. Both auditors accepted the four original producer packets and
rejected the six disallowed predicate cases on local, package-internal and
cross-unit procedure calls. The seven original application-unit reports contain
18 assumptions under Effects claims, all Effects. A separate check of the
earlier executable cohort verified the archived report hashes and found 17
Effects assumptions across its 11 application-unit reports from ten programs.

Five final-policy GNATprove selectors checked the complete named subprograms on
guest CPUs 4–5 with two workers and a 16 MiB stack. Each selected owner has
SPARK status `all`. The raw reports record seven proved flow checks and 25
proved verification conditions. Their skip and `pragma_assume` arrays are
empty. The run manifest and hash-verified archive retain the original managed
logs, reports, solver summaries and available Why3 session records.
[Run manifest](focus.json) · [Original evidence](focus-evidence.tar.gz)

| Selected owner | Managed run | Flow checks | Proof checks |
| --- | --- | ---: | ---: |
| `Permitted_Reference` | `20261204T184440-334e2705155d` | 1 | 1 |
| `Reference_Policy` | `20261204T184532-a5671868d675` | 2 | 6 |
| `Reference_OK` | `20261204T184640-ee57cc984530` | 1 | 8 |
| `Raw_Reference_Policy` | `20261204T184741-b068e7c2cefe` | 2 | 0 |
| `Mixed_Reference_Congruence` | `20261204T184833-87dd8b5e1473` | 1 | 10 |

## Repaired Report containing unit

Run `20261204T185041-e016bd2ea762` completed
`dev.py prove --unit silver_library_reports.adb` on the repaired Ada and
auditor sources in 3,431.575 seconds. Four workers used guest CPUs 0, 1, 4
and 5. The canonical policy checked 288 entities, 393 flow checks and 3,726
proof checks. All proof records have severity `info`, and the three skip or
assumption arrays are empty. All 39 freshly written Why3 sessions contain
proved root markers. The check trees retain two Alt-Ergo timeouts and three
Z3 memory exits alongside the successful results. The ten-member archive
was read back against its member hashes. Its workspace inventory identifies
the separate host-retained terminal archive containing original solver
inputs and outputs. [Run and member hashes](unit.json) · [Original reports and solver summaries](unit-evidence.tar.gz)

The current auditor maps all 84 changed Report declaration/body entries to
their verified owners. Joining the retained supporting units now covers
103 of 174 named changed entries and all seven requested callers and exports.
The outstanding 69 body and two specification entries belong to the running
`Silver_Output_Profile` unit. Complete native, Lean/source, regression and
delivery review evidence remain separate. [Partial ownership join](partial-native-ownership.json.gz)
