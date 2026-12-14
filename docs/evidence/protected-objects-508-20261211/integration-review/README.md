# Protected object integration reviews

## December 14 receipt repair

[Review #532](../../../protected-objects.md#response-to-the-december-14-review)
reopened the Linux decision on PR #513. The [renewed delivery record](delivery-review-532.md)
connects the [reader and gate proofs](receipt-review-532.md), [compiler audit](native-full-532.md),
[control review](controls-review-532.md) and [1,015 regression assignments](applicability-532.json).
The [cost record](validation-cost-513.md#receipt-review-and-repairs-under-532)
includes failed iterations and identifies overlapping runs.

## Earlier Linux delivery

The [independent delivery review](final-delivery-review.md) and
[independent native review](terminal-native-review.md) accepted the Linux
implementation and evidence at `5e8a4a7a2e`. The lead confirmed the
omitted catalogue entry and ceiling exception in the language summary.
The [documentation correction](https://github.com/berkeleynerd/silver/commit/c524313cea)
also reconciles report ownership, configuration, the producer completeness
assumption and the profile body and specification counts. The delivery
reviewer checked the exact correction and cleared the publication condition.
The compiler, Lean sources, tests and sample inputs did not change.

These Linux x86-64 reviews cover specific concerns on PR #513. Each report
identifies its original inputs and limits. The first round covers the changes
through `5360f4a3ba`. The December 13 reviews cover the later Ada changes
through `aff6ab568e` and the independent report auditor through `14c5b2dbe7`.
The [complete native audit](native-full-531.md) passed on
`006bd7af11` after [standalone helper verification](focused-repair-531.md)
and [cache separation](cache-budget-531.md). The
[independent source review](independent-530.md) and
[complete Lean audit](lean-complete-531.json) cover the same governed inputs.
The [independent regression review](independent-984.md) accepted all
[984 assignments](affected-regressions-531.md) including the Singleton
update at `bcfaec64f1`. The
[delivery record](../../../protected-objects.md#delivery-assurance-and-validation)
connects the final inputs and the earlier scoped reviews.
The [finding dispositions](../../../protected-objects.md#review-findings-and-repairs)
link each repair to its issue and evidence. The
[validation cost record](validation-cost-513.md) distinguishes managed
run time, overlapping work and per-module memory diagnostics.

## Admission and report handling

The [native review](lead-review-native-417.md) found a hidden Boolean
literal that could pass admission. The [visibility repair](../component-literal/)
checks names at the declaration, before installing the new component.
It includes the counterexample, proof results and adjacent controls.

The same review found wrong numeric owners, displaced flow witnesses
and direct calls recorded under a protected action. The
[report recheck](lead-review-repairs-511.md) confirms the original repairs
and identifies a residual case where both the owner and the file change.
Commit `972ceb32e5` reserves the full protected specification span,
including private bounds. The [report controls](../../../../tests/test_protected_reports.py)
exercise both readers. [Runtime edges](../../../../src/silver_protected_report_evidence.adb)
retain their actual owners.

## Source and execution proofs

The [early review](lead-early-proof-review-417.md) required coverage of
the protected obligations on the same job used to build the artifact.
The [tool recheck](lead-tool-rereview.md) confirmed the inventory and
job changes and found two gaps in the receipt argument. The
[receipt review and addendum](receipt-recheck-417.md) cover the
file-derived receipt, direct and runtime masks, getter sites, name widths
and exact proof step. The [external assumptions](../../../trusted-boundary.md#library-level-protected-object-boundary)
include the producer's identification of retained original sites.

The [ordered execution recheck](ordered-recheck-417.md) confirmed the
updated completion theorem. It identified a Boolean assignment where the
getter could disappear from the trace. Commit `a2900a427f` requires the
getter visit, and `76f434cf50` fixes the source readers throughout the
receipt traversal. The addendum rechecks the two-statement example.

## Focused integration controls

| Linux managed run | Scope and result |
| --- | --- |
| `20261213T001721-12771ba38404` | Ordered execution and report sites passed with a fresh audit of 132,718 declarations. |
| `20261213T001651-fdf109618d08` | ALI name widths and emission passed with a fresh audit of 144,144 declarations. |
| `20261213T002430-ae616d6c99ff` | All 16 source policy tests passed after updating the checked-in certificates and separating the five driver and report file bindings. |
| `20261213T002714-c5d82acc5499` | The authoritative source facade and its 47 file bindings passed the focused audit. |
| `20261213T002645-3449667828a2` | The dense protected package at 4,096 bytes passed admission, proof, build and execution with a 16 MiB stack. The extra byte failed admission. |
| `20261213T002852-32b155300e00` | Four tests passed for completion order and singleton count, writable aliases, ordinary selection and observable mailbox mutations. |
| `20261213T002934-08a6c55dd1ce` | The real driver with substitute tools and retained reports accepted the intact control. A missing configuration blocked build. Changed configuration bytes after build blocked publication. |

The last three rows use the native sources from `02921c309e` with the
individual test changes integrated in `c93288ee15` and `5360f4a3ba`.
The [assurance account](../../../assurance.md) describes what the
candidate proofs claim. Example results apply to the exercised inputs.

## December 13 follow-up

The [execution review](execution-review-513.md) at `2880e51fcc` accepted
the single-caller trace, including getter placement, wrapper expansion,
copy-back and locking. The [artifact review](artifact-review-513.md)
identified a root substitution and a hard-coded tool patch. In the protected
route both report readers now reject the package root and Main as assumption
targets. They still allow claims owned by those roots. The ALI check accepts a
common canonical FSF 16.1 patch across both units. The Python auditor checks
the SARIF release as well. The retained real producers use 16.1.0. The
16.1.12 variant is a synthetic control.

The [recheck](review-repairs-513.md) accepted both repairs at `a5c5d5561b`
and found that an individually permitted reference could duplicate a token
or leave half of a retained call's assumptions. In `20261213T010128-57cf2efd21d0`
both readers accepted all six corruptions. The [follow-up review](pairs-rereview-513.md)
accepted the per-target check in `aff6ab568e`, including the independent raw
and bounded specifications and the projection argument. The [producer account](../../../protected-objects-report-capacity.md)
describes the exact combinations. The [stack record](../stack/) covers the
separate recursive Boolean reader repair.

| Focused Linux run | Result |
| --- | --- |
| `20261213T004407-6e34943b097d` | Four failures reproduced the two root substitutions in both readers. |
| `20261213T004755-b92b3a1f70d6` | All 32 then-current report tests passed with the root guard. |
| `20261213T005045-eb678e25dd31` | The version reader and observed receipt passed a fresh focused Lean audit of 231,740 declarations. |
| `20261213T010019-4806ad2c0a3d` | GNATprove discharged all 242 checks in the protected report evidence unit. |
| `20261213T005630-d127d5115925` | The Boolean candidate, expression semantics and reviewed shape passed a fresh focused audit of 23,724 declarations. |
| `20261213T010237-39645f25df65` | All 18 Python report methods passed after the assumption-set repair. |
| `20261213T010503-20f402613ef3` | All 38 Python and native report methods passed on the combined repair, including the original reports, reordering and whole-edge elimination. |

The scoped independent reviewers and the proof designers were assigned
GPT-6.3 Astra Max. GPT-6.2 Sol High prepared the stack guidance. Exact
backend effort, token and billing telemetry were unavailable. These static
reviews and focused runs preceded the complete delivery checks above.

## Native verification and independent report checks

The [Boolean review](boolean-review-513.md) confirmed that the extracted atom
helper preserves lookup, progress and result positions. It checked all nine
stack probes and reconstructed the 728,363-byte output reader from the eight
certificate fragments. The five focused native selections in the
[scope review](native-scope-513.md) discharged 82 checks in total.

The same scope review identified four advisories in the protected evidence
unit that would block a complete compiler audit. All 242 flow and proof
checks had succeeded. The [advisory review](native-advisories-review-513.md)
accepted `cd4c28dd59`. The two existing diagnostic classes now include
that compiler body, with the same metadata and cross-report checks.
Application permissions and proof counts are unchanged. The control failed
on the earlier auditor in `20261213T012815-de986c6982ed` and all 82
evidence tests passed in `20261213T012843-acc138a13dac`. The retained
native and SARIF reports agree on one array-initialization and three
operator-reassociation notes at the four reviewed coordinates.

Driver run `20261213T001404-8274ce81ab18` covered all 15 expected entities
in 4,420 seconds with one worker. All 44 flow and 230 proof checks passed.
CVC5 reached its 1,000 MB limit on 22 attempts and timed out at 60 seconds
on two more. Z3 discharged all 24. One timeout was in
`Same_Package_Sources`, the rest of the limited attempts in `Compile`.
These were individual solver results. The driver and imported interfaces
match, but the checkout had earlier versions of three other bodies, an
earlier auditor and different generated paths. This result supplies modular
driver coverage only. The complete audit must check its own generated paths.

The [capacity review](capacity-review-513.md) reproduced the 265,326,519-byte
bound for each projected application report, leaving 3,108,937 bytes in the
buffer. It identifies the separate storage used for runtime units and the
producer assumptions behind the calculation.

## Ordinary package witnesses and shared fixtures

The [filename review and recheck](filename-review-514.md) confirmed that the
[long-name repair](../../package-artifact-names-20261211/) preserves the
original bytes. It also found that an ordinary package's mandatory SARIF
witness could name a different operation or a different path with the same
basename. Run `20261213T013105-89cd77c5cd27` reproduced all four missing
rejections with the long name and a real package named `Pkg_Unit`.
Commit `14c5b2dbe7` requires exact physical locations and logical owners
for required proof, termination and output-initialization witnesses in
both application units. All 180 selected tests in
`20261213T013232-3a09a7872581` passed, including those corruptions.

The [regression review](regression-scope-513.md) identified two more test
classes that reuse the package compilation helper. Run
`20261213T013633-632e84665e17` confirmed that the expression-function
class could not call the new audit method. Commit `245c444ac1` makes the
audit a shared function and retains the six-unit check. The managed build
`20261213T013807-65ac74719b94` retained the same compiler binary.
All 38 package, expression-function and initializer tests passed in
`20261213T013835-a2ad5be8e9e0`. The 180-test and 38-test selections overlap
on 33 methods. Linux manifest run `20261213T014220-3fe09c8f1c8a` at
`245c444ac1` passed both methods in 1,351.655 seconds with one worker
and a 65,536 KiB soft stack. All 97 ordinary and three protected programs
passed admission, proof, report checks, build and execution. The two
test runs on this revision matched all 3,287 inputs each. The compiler build
matched all 2,694 inputs. The [comparison with the full suite](regression-terminal-5cd946.md)
accounts for the shared fixture and the manifest. The [tasking assessment](../../../../rosetta/assessment-protected-objects-20261211.md)
passed all 12 Rosetta tests in `20261213T012915-ed8b612df76f`. Recheck
them when the supported language changes.

The lead selected GPT-6.3 Astra Max for the Boolean, native scope, compiler
advisory and capacity reviews, GPT-6.3 Astra Extra High for the filename and
regression reviews and GPT-6.2 Sol High for the draft documentation corrections.
Each review records the measured interval where available. The documentation
pass took about four minutes and used the retained evidence. Exact runtime
model settings, token counts and costs were unavailable.

## Final focused native coverage

The [terminal review and #530 finding](native-coverage-530.md) qualify
the earlier entry assessment below. The former protected report selection
checked four procedures only in their callers. The first complete native
attempt had one unproved postcondition in a separate declaration reader.

The [independent pre-integration review](native-eligibility-513.md) examined
67 successful selections before the report unit finished. The
[selection index](focused-native-513.json) includes those runs and the
subsequent whole-unit result. The two individual assumption checks overlap
the unit. The index records historical selectors at the line numbers of their
respective runs. Unit checks replace the policy's `-U` with `-u` and the unit
name. The review explains the modular use of results from other revisions.

On December 13, Linux run `20261213T011242-390fb0063a6c` at `aff6ab568e`
discharged 429 flow and 3,999 proof checks in 8,060 seconds on two workers.
The owned declarations matched all 317 expected entities, including both
`Audit_Of` and all three `Source_Name_Valid` overloads. The command,
completed proof phase, unit summary and coverage agreed. No required check
was skipped, suppressed or justified. Alt-Ergo timed out on
`Mixed_Record_Congruence` goals `def'vc.504` and `def'vc.547`. CVC5 and Z3
each proved both goals. The 273 Why3 sessions written during the run all
recorded success and contained no memory-limit result.

The 782 diagnostic entries matched the SARIF results by rule, severity,
file, position, message and suppression status. The same categories occurred
in `20261211T180450-acbe26bd95ba`. The count of vendor big-integer validity
notes rose from 698 to 722 and numeric-variant warnings from 27 to 29.
The 17 recursive-contract warnings, 12 reassociation notes and two loop
unrolling messages were unchanged in count. These notes do not discharge
proof obligations.

The full native run `20261213T032836-14d24d2ab52e` started at `245c444ac1`
with retained sessions and cache entries. Its 2,694 prepared inputs and 12
tool identities matched build `20261213T013807-65ac74719b94`. All 156 tracked
native inputs matched `b7707964a9`. The complete project result and its
own generated-path and report checks are separate from the focused results.

The [compiler memory increase](compiler-budget-513.md) applies to subsequent
managed proofs. The focused declaration reader passed all 16 checks with
the new 4,000 MiB per-solver allowance. The record also covers the refreshed
Linux build, 153 tests and the cached complete Lean check with a fresh audit.
The original full run retains its 1,000 MiB setting.
The next full invocation encountered the same open postcondition.
The [solver cache review](cache-budget-531.md) explains how the earlier
failures were reused and how #531 separates proof settings.

## Full-source extraction of Concatenated_Last

Run `20261213T010710-642445830277` failed before audit at line 157 of
`ComposeHelperSourceCandidate.lean`. The direct reduction of the whole
source against the rendered function body reached Lean's recursion limit.
The 124,892-token source contains one definition, occupying tokens
25,219 through 25,500 with zero-based numbering, including its named end.
The [repair](../../../../proof/Silver/ComposeHelperSourceCandidate.lean)
checks the typed rendering in the corresponding part and separately proves
that unique extraction from the whole source returns the same body. The
theorem, source pins and resource limits are unchanged.

At `b7707964a9`, all 16 source-policy tests passed in
`20261213T024402-a52f2548ac98`. The helper and its enclosing Compose
candidate built in `20261213T025218-475dc8787bc9`, taking 955 seconds and
1.6 seconds respectively. Module builds alone establish neither completion
of that focused audit nor complete source correspondence.

The 109 requested targets in that run passed a fresh axiom audit of
174,807 declarations across 2,664 modules. The Boolean certificate build
in `20261213T010147-0052755abc5a` completed all eight fragments, their
reconstruction and the actual-source theorem. The recheck with provenance
at `b7707964a9` in `20261213T040129-8617a29f20c0` audited 106,873
declarations across 209 modules. The two focused checks at this revision
matched all 3,040 shared files, 2,930 workspace inputs and both Lean tools.
These counts overlap.

## Private components and the selected workers

The [endpoint review](endpoint-correspondence-513.md) at `31bab5cd69`
accepted the unique full-source extraction and identified a separate gap.
The old private declaration proof installed model callbacks in the object
reader. It did not establish what the physical workers would return for the
scalar constraint and the Integer or Boolean initializer after hiding an
outer name. The review found no instance of an incorrect native result.

The [static recheck](endpoint-component-review-513.md) examined the repair
at `3139e1ecd8`. The comparison starts before the literal test on each
reachable invocation of `Package_Object_At`. It covers rejection, including
an invalid final component after earlier metadata writes. The
[reader tests](../../../../tests/test_protected_object_readers.py) include
a component shadowing a package constant, explicit bounds, references to
prior private fields and a missing final semicolon.

The [regression scope review](regression-applicability-3139.md) identified
which results the repair affected. The [terminal review](regression-terminal-5cd946.md)
checked the proposed assignments against the final logs for this revision.

At `b7707964a9`, before the private component repair, the combined check
`20261213T040320-ddb42b9934b2` passed for
`Silver.ApplicationPackageBodiesSourceChecks` and
`Silver.ProtectedCurrentSourceSafety`. It audited 258,638 declarations in
2,686 modules. Its three Linux workers used CPUs 0, 1 and 4, one thread and
a 16,384 MiB threshold per Lean process. That result covered the extraction
repair and the Boolean source reconstruction but still had the old model
callbacks.

### Component proof and admission controls

The first two focused checks (`20261213T052657-38e5a9a0d17d` and
`20261213T053124-fef264fbf89d`) failed during elaboration. The proof needed
the native local state and transfer types. Comparing continuations directly
also reached Lean's 200,000-heartbeat limit. The
[loop transfer](../../../../proof/Silver/ProtectedDeclarationPhysical.lean)
now compares entry, the member step, the private boundary and the finish
separately. That module built in 8.7 seconds in
`20261213T053334-0624005216ab`. This run and `20261213T053430-c5e342a0a65f`
then exposed the unqualified procedure name and the local definitions
preceding the final quantifiers. The
[component comparison](../../../../proof/Silver/ProtectedPhysicalComponents.lean)
selects the declaration procedure explicitly and reduces those definitions
before introducing the quantified inputs. The limits and external premises
are unchanged.

Linux x86-64 run `20261213T053517-bb3c7c0f158c` checked
`Silver.ProtectedPhysicalComponents` on the bytes committed at `5cd9461531`.
Lean 4.34.1 used CPU 7, one worker, one thread and an 8,192 MiB threshold.
The incremental check took 47.867 seconds. Its fresh axiom audit covered
215,139 declarations in 1,888 modules with only `propext`,
`Classical.choice` and `Quot.sound`. All 3,044 shared inputs, 2,934
workspace files and two tool hashes matched. The
[independent follow-up](endpoint-component-delta-513.md) closed the
component finding at this scope. The public endpoint requires a separate
check on the repaired inputs.

The matching build `20261213T053722-a7352b4bca76` used one worker and
a 65,536 KiB soft stack. Its 12 tool hashes agreed with the native audit
build. The 30 additional Alire index files and one settings difference
are outside the compiler sources. The two generated path bindings agreed
after checkout-root substitution. The compiler binary is checkout-specific.
Run `20261213T053749-c4e1056b7dd5` passed all 12 protected reader tests and
`20261213T053825-d1c3cb8bdf25` passed all 16 compiler source-policy tests.
Each matched its 3,291 captured inputs. Fresh discovery found the same
984 methods across 70 modules. The four new cases extend an existing method.

### Repaired public endpoint

On `5cd9461531`, run `20261213T054016-7327423e5cd7` rechecked both
`Silver.ApplicationPackageBodiesSourceChecks` and
`Silver.ProtectedCurrentSourceSafety` on Linux x86-64. The three workers
reused the earlier endpoint workspace on CPUs 0, 1 and 4 with one thread
and 16,384 MiB per process. The incremental check took 263.937 seconds.
A fresh axiom audit checked 258,744 declarations across 2,691 modules.
The retained log includes the four new component modules and the public
endpoint. All 3,044 shared inputs, 2,934 workspace inputs and both tools
matched the component run. The 13 changed Lean sources and four additions
within them account for every difference from the preceding endpoint
inputs. Neither focused run covers the entire project.

## Complete Lean check on the repaired sources

Linux x86-64 run `20261213T054545-6beb9dc55f9c` passed at
`5cd94615316ad2ce3676d47a52d16e7d4d94d0ca`. The
[receipt](lean-complete-513.json) records the input digest, tool hashes,
phase times and SHA-256 of the archived log, detailed evidence and journal.
The full input maps match the repaired endpoint run. The 3,044 shared files
and 2,934 workspace inputs also matched the publication tree at `fa48dece1b`.
A separate comparison after the run matched all 17,584 compiled artifact
hashes in the idle workspace.

Lean 4.34.1 built `Silver.Audit` incrementally and executed the axiom audit
afresh. The import inventory matched all 2,932 tracked project modules.
The audit checked 280,676 declarations and allowed only `propext`,
`Classical.choice` and `Quot.sound`. The 120.077 seconds of managed time
include 82.513 seconds for the build and 11.854 seconds for the audit.
The job used three workers on CPUs 0, 1 and 4, one thread and a 16,384 MiB
threshold per process. It reused the focused builds. Neither a clean build
nor the optional separate kernel replay was run.

The lead integrated the two loops and package endpoint. The hidden-frame
and physical-reader subthreads each took about four minutes. Both were
assigned GPT-6.3 Astra Max. The focused checks exposed elaboration errors in
the loop and package integration, resolved above. The three independent
component and endpoint inspections took 5 minutes 51 seconds, 2 minutes
15 seconds and 34 seconds respectively. The regression applicability review
took at least 231 seconds. These intervals overlap other work. Exact runtime
model variants, efforts, token counts and cost were unavailable.

The [independent integrated proof review](integrated-proof-review-5cd946.md)
accepted the Lean and source-correspondence claims on this revision. It
traced the physical declaration, operation table, ordered execution,
obligation inventory and selected tool job, including the limits of the
native and producer premises. The reviewer also matched every focused
endpoint artifact entry to the complete manifest. The GPT-6.3 Astra Max
review took 6 minutes 2 seconds. It covered the proof and source
correspondence. The native audit, regressions and overall delivery decision
have separate evidence.

## Regression coverage before Rosetta promotion

The [independent terminal review](regression-terminal-5cd946.md) accepted
all 984 methods in 70 modules at `43073ea3a6` under the
[regression reuse policy](../../../../development.md#proof-loop-and-validation).
The [method assignments](applicability-components.json) identify one
successful run per method, including both manifest tests. The run records
include the prepared fingerprints, event and log digests, actual
affinities, elapsed times and outcomes. The lead checked the nine pairs
of digests, assigned outcomes, test module bytes and the four terminal
input comparisons. No method was pending on these inputs.

The 64 MiB Linux x86-64 suite at `aff6ab568e` passed all 983 methods
in 17,217.549 seconds of test time, or 17,232.812 seconds including
managed setup. It covered the deep protected action, counted procedure
and maximum dynamic expression. The later compiler-advisory method and
the affected existing methods have their own results. The earlier 16 MiB
suite ran for 17,213.866 test seconds and failed the counted procedure.
None of its 971 passes count toward coverage. The superseded source-policy
check also contributes no methods.

| Scope | Passed | Assigned | Test seconds | Managed seconds |
| --- | ---: | ---: | ---: | ---: |
| Full suite at `aff6ab568e` | 983 | 757 | 17,217.549 | 17,232.812 |
| Report auditors and application controls | 180 | 147 | 192.265 | 206.047 |
| Shared package fixture and its callers | 38 | 38 | 191.867 | 206.710 |
| Sample manifest, all 100 applications | 2 | 2 | 1,351.655 | 1,366.057 |
| Protected declaration readers | 12 | 12 | 15.162 | 26.169 |
| Compiler source policy | 16 | 16 | 8.414 | 19.776 |
| Rosetta assessment before promotion | 12 | 12 | 4.834 | 18.746 |

The runs overlapped. The terminal review took at least 135 seconds with
GPT-6.3 Astra Extra High selected. Exact live model, effort, token count
and cost were unavailable. The [later coverage record](affected-regressions-531.md) replaces
the 12 Rosetta results for Singleton and identifies the affected reader
and cache checks on the delivery inputs.
