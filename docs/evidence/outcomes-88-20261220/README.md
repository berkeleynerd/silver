# Unsuccessful application proofs on Linux x86-64

[Owner decision](https://github.com/berkeleynerd/silver/issues/723) ·
[Diagnostic guide](../../unbounded-programs.md#reading-an-unsuccessful-proof) ·
[Proof scope](../../assurance.md#an-unsuccessful-proof-command) ·
[Trusted calls](../../trusted-boundary.md#compiler-implementation-and-runtime-imports)

The [implementation](https://github.com/berkeleynerd/silver/commit/4fd14f67475b70d86e51885db57baa7aec96f375)
and [review repairs](https://github.com/berkeleynerd/silver/commit/76ddb99a79291b4f775e5e3bff4838c4e346a048)
cover the current invocation under #724, #725 and #726. The delivery
revision for the checks below is `76ddb99a79`. No application can build
on diagnostic evidence. The original source, mandatory Bronze and Silver
proof, complete successful-report audit and 4,096-byte rule still apply.

The JSON files use `<checkout>` and `<regression>` for the two local
installation roots. Tool and version hashes cover the original bytes.
This record makes no native macOS or remote CI claim.

## Evidence for the decision

The reader keeps ordinary votes local to a goal and accumulates findings
across goals and files. For instance, the retained step-limit failure also
contains a counterexample timeout and proved siblings. The driver reports
the step limit and counterexample search separately. It preserves evidence
of the siblings and the foreign source. It never promotes those findings
to a successful Main proof.

The [report tests](../../../tests/test_proof_outcomes.py) build the actual
driver in a path with spaces. They substitute external proof and build
commands. They check the absence of a build call, executable, publication
message and application output on failure. They compare the author bytes,
workspace and returned status. They replay the [two failed driver proofs
and 4,096-byte control](../driver-712-20261220/README.md), including a
swap of the Main and I/O reports, and a [real check with both timeout and
memory results](../boolean-objects-20261030/full-native-failed-194142/silver_output_profile.spark.gz).
These replays exercise the handling of recorded evidence. They do not
reproduce exhaustion on this host.

Other cases supply incomplete trees, invalid votes, waiver markers,
missing sections, foreign check origins, flow failures and conflicts
alongside limits. They cover local input, package snapshots with and
without Ravenscar configuration, selected runtime files, altered sources,
missing files and an unwritable output descriptor. A zero-status control
exercises the original success path. The [Linux launch tests](../../../tests/test_proof_launch.py)
wrap the outer `system` symbol and observe a single call. A return of −1
with ENOMEM or EAGAIN identifies an outer resource error. EACCES remains
unattributed. A normal exit 137 with stale ENOMEM leaves the cause
unknown. Each returns status 3.

Application proof retains 100,000 steps, timeout 0, 1,000 MiB per prover
and one worker. The complete compiler proof uses a separate policy. No
matched ordinary SPARK experiment establishes common exhaustion here.
[Parent #88](https://github.com/berkeleynerd/silver/issues/88) remains
open for the [retained configuration work](../../unbounded-programs.md#which-limits-apply).
This includes supervision and descriptor handoff, process and environment
bounds, backend emission, timing and resource control, and their joins
with storage and tool capacity. No optional proof mode, larger admission
bound, deferred #119 study or new tool configuration is selected.

## Focused proof and repairs

[Report hashes and entity names](focused-review.json) describe the five
whole-unit checks with the final compiler policy. Each uses a focused
cache separate from complete proof. Each ordinary attempt group has at
least one valid result.

| Unit | Managed run | Flow | Proof | Groups |
| --- | --- | ---: | ---: | ---: |
| Report reader | `20261220T185108-168ed65d8f75` | 12 | 17 | 44 |
| Diagnostics | `20261220T185547-ac2bff5273e0` | 11 | 72 | 204 |
| Platform | `20261220T185736-bdbd5a7ece02` | 37 | 132 | 313 |
| Process interface | `20261220T184741-712a0b2ca5e9` | 0 | 1 | 1 |
| Driver | `20261220T183742-88cba408e751` | 46 | 240 | 986 |

The process interface includes the three trusted imports `Spawn`,
`Free_List` and `Errno`. [The evidence policy](../../../scripts/check_evidence.py)
pins the revised declaration. GNATprove checked the local driver
procedure `Failure` at all 34 calls. There is no separate whole-domain
proof of that inlined procedure.

The process run preceded edits to two unrelated bodies. The driver run
used a separate checkout with earlier reader files and diagnostics body.
The platform and diagnostics contracts, driver, and every source defining
a reported check or entity matched. The compiler and prover binaries
matched across installations. The generated paths, GNATprove version
output and Alire settings reflect the checkout roots and the Alire index
timestamp. The complete run checks the final installation and bodies.

* Run `20261220T182339-6dd4560df27d` left a loop invariant open. Explicit
  preservation of `Complete` through observers fixed the missing frame.
  The reader passed in `20261220T183914-d6865732f25a` before final repairs.
* The initial diagnostic proof `20261220T184023-b229a9a85788` was
  interrupted after isolating a string-bound problem. A nonempty Ada
  string can begin at the largest positive index. The repair rebases the stem
  before adding a suffix. The full caller domain then passed in
  `20261220T184418-c2ade23723e3`.
* Test run `20261220T182939-ecc9fbf1fbdb` exposed an output exception
  before proof. The diagnostic probe reproduced it on the acceptance
  notice. Acceptance and failure notices now use best-effort writes.
  The nine initial tests passed in `20261220T183434-e6c47cc3bbfe`.
  All 16 final report and launch tests passed in
  `20261220T185633-4ef86bf3c03c`. The 82 evidence tests passed
  on an earlier snapshot in `20261220T184654-1b563d12a384`.

## Lean

The [focused check](lean-focused.json) built the outcome, tool driver
and authoritative-source targets. It includes the failure branch proof.
It visited 2,254 modules and audited 233,864 declarations. A superseded
build and a failed coercion proof preceded the successful rendering of
finite digits. Two subsequent Ada body edits left the Lean sources and
embedded inputs unchanged.

The [complete run](lean-complete.json) matched all 3,313 captured inputs
against the integration revision. It used Lean 4.34.1 with six workers
and six threads on CPUs 2–7. The incremental build took 63.039 seconds.
The fresh axiom audit took 10.731 seconds. It visited 3,190 modules and
checked 309,040 declarations with only `propext`, `Classical.choice`
and `Quot.sound`. No separate kernel replay was run.

The Lean results cover the source-linked goal combination rules and
terminal driver branch. The executable reader's SPARK contracts and
safety checks complement those results. The argument assumes the
documented external boundary. It does not prove arbitrary JSON recovery,
the completeness of a damaged report or a physical cause for a limit.

## Native integration

[Complete evidence](native.json) for `20261220T190349-11dad2d5bd2a`
records GNATprove 16.1 on Linux x86-64 with six workers on CPUs 2–7.
The runner used `scripts/dev.py prove --full` and forced all units with
the standard compiler policy, including 60 seconds and 4,000 MiB per
prover. The cache had entries from the same policy and Alire lock. No
earlier complete sessions were present. Managed elapsed time was
1,295.6 seconds.

* All 2,781 native inputs matched at verification, including 172 Git
  paths at the reviewed revision. The full and focused cache paths differ.
  Live and archived reports, provenance and command records matched.
* The full audit covered 91 units, 1,677 entities, 2,656 flow checks and
  22,374 proof checks. It recorded 20 imported and 62 vendor specification
  entities. All 31,894 SARIF rows reconciled to checks and diagnostics.
  The five focused units matched the full check locations, rules, owners,
  messages, coverage modes and diagnostics. The driver transcript again
  included all 34 calls to `Failure`.
* Each proof row had a nonempty tree. All 70,737 recorded goal groups had
  a valid ordinary or trivial result. The observed 69 Why3 session files
  contained 3,727 goal elements, all marked proved. Cached work makes the
  session inventory only a subset of the report evidence.
* A Z3 attempt at `silver_output_profile.adb:6527:32` reported out of
  memory. CVC5 and Alt-Ergo both returned `Valid` for the same assertion.
  The run needed no retry for that check. The report alone does not date
  the losing attempt or establish machine exhaustion.

## Regression

[Linux build and test records](regression.json) cover the same Git revision
in two checkouts. The delivery build `20261220T185820-b67ec2463873`
and regression build `20261220T190200-da8b5e8fe477` both passed.
All 172 tracked build inputs and 12 tool binaries matched. The generated
files reflect the two checkout paths. Alire settings also differ in the
index timestamp. The regression compiler matched the executable captured
by `20261220T190239-9987f0ae8829`. All 3,597 tracked test inputs matched
the commit. Seven additional fixture files outside that selection matched
in both checkouts, including the mailbox manifest and three compressed
source blobs. Their uncompressed hashes matched the fixture keys.

The unfiltered suite ran with CPUs 0–1 and a 65,536 KiB stack.
It passed 1,167 tests in 9,803.381 seconds, including all 16 launch and
report tests, the maximum dynamic expression and both sample groups.
The [sample manifest](../../../samples/manifest.json) includes 98 ordinary
and nine protected entries. No test result was composed from a rerun.

The first log count recognized 1,144 single-line verdicts. Another 19
tests printed output between their names and their verdicts. Four used
two-line descriptions. Comparing each recorded result in order to
unittest discovery on the pinned checkout accounted for all 1,167
distinct methods with one pass each. The managed journal, wrapper
exit and unit test summary agree.

## Review and disposition

Independent reviewers compared `4fd14f6747` with `5b34979084` and
checked the fixes at `76ddb99a79`. Neither found an outstanding blocker
in the revised source.

* The reader review covered 1,221 rows across 65 reports. Revisions
  account for coverage labels, missing dependencies and check origins,
  waiver markers and the difference between a counterexample branch
  and an actual counterexample. Tests preserve the simultaneous limit
  and coverage findings.
* The driver review identified a lost mismatch when a later I/O operation
  failed, wording that presumed a command had launched and a missing
  package control. The revised comparison preserves both observations.
  The message is neutral about launch. The package test checks the
  exact selection. Documentation distinguishes Ada and C interfaces
  and the executable status from erased proof observations.

### Round record

Agentsview reported GPT-6.3 Astra and GPT-6.2 Sol for the sessions below.
Efforts are the assigned settings. Runtime effort confirmation was unavailable.
Times span each recorded session, including waits and follow-ups. Sessions
overlap. The USD estimates come from usage telemetry. Actual charges are unknown.
Native times above are separate.

| Work and result | Model and selected effort | Seconds | Output tokens | Est. USD |
| --- | --- | ---: | ---: | ---: |
| Surveyed existing evidence and producer limits | Astra Max | 296 | 8,124 | 2.99 |
| Connected the proof command result and diagnostic path | Astra Max | 582 | 15,344 | 5.87 |
| Built failure replay and status tests | Sol Extra High | 1069 | 19,550 | 0.69 |
| Linked the Lean decisions and driver branch to source | Astra Max | 1450 | 27,390 | 8.62 |
| Identified invalid votes, partial reports and mixed limits | Astra Max | 233 | 7,174 | 1.65 |
| Reviewed the driver, fixtures and interface repairs | Astra Max | 338 | 10,257 | 2.58 |
| Checked reader coverage and retained rows | Astra Max | 338 | 9,686 | 2.98 |
| Compared Lean inputs and modules to Git | Sol Extra High | 303 | 11,285 | 0.46 |
| Checked regression and build inputs across worktrees | Sol Extra High | 462 | 18,673 | 0.57 |
| Independently checked integrated proof inputs, scope and fixtures | Astra Max | 180 | 5,851 | 1.77 |

The lead integrated the reader, repaired the implementation and reviewed
the results. Available lead telemetry from 18:14 through 19:12 UTC on
December 20 records GPT-6.3 Astra, 89,509 output tokens and an estimated
USD 27.26. Lead effort and a complete lead cost for the round were
unavailable. The lead totals exclude subthreads.

The independent integration review of `76ddb99a79` confirmed native and
Lean coverage. It identified the mailbox fixture inputs in addition to
the three replay archives. The regression comparison includes all seven
files.

The same reviewer independently compared the final transcript with
discovery and verified all 1,167 passes, all 3,605 captured test inputs,
the additional fixtures and the build records. The review found no
remaining blocker for #724–#726. The follow-up took about 80 seconds
at the selected Astra Max setting. Separate runtime and usage figures
for this follow-up were unavailable.
