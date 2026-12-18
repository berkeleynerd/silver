# Focused verification for the periodic worker

[Delivery](README.md) · [Native selections](focused-verified.json) ·
[Entities by unit](focused-report-entities.json) · [Input differences](focus-delta.json)

## Native contracts

The six managed selections used the final compiler policy. Check counts
refer to the named scope, including its contracts. The totals overlap
the complete result. The [unit inventory](native-full-inventory.json)
records full-run diagnostics, solver groups and owners.

| Native selection | Revision | Managed run | Entities | Flow | Proof |
| --- | --- | --- | ---: | ---: | ---: |
| `silver_static_tasks.adb` | `b0b0850062` | `20261217T005529-96dbb7938d31` | 16 | 41 | 165 |
| `Inspect_Tasks` at `silver_output_profile.ads:168` | `62116a8ac0` | `20261217T152410-5f333e8f7c0e` | 1 | 6 | 34 |
| `Read_Form` at `silver_output_profile.adb:9697` | `62116a8ac0`, exact body before commit | `20261217T151247-7d616e46d16d` | 1 | 2 | 18 |
| `silver_static_task_evidence.adb` | `057ceedc68` | `20261217T010702-af3f12605c6c` | 22 | 55 | 101 |
| `silver_catalogue.adb` | `ff96fa1a5c` | `20261217T012009-16a2b60689fb` | 8 | 6 | 27 |
| `silver_library_reports.adb` | `057ceedc68` | `20261217T010908-539105bb71cb` | 328 | 444 | 4,204 |

The [task reader](../../../../src/silver_static_tasks.adb) checks the
context, declarations, bodies, timing sites and protected target.
The inspector calls `Task_Context` and passes the result of comparing the
header with the original start to `Completions`. The first selector used
the body location. Its 40 checks did not satisfy the declaration audit
and the run failed. The table uses the successful declaration selector.

The [ALI unit](../../../../src/silver_static_task_evidence.adb)
checks the clock rows, order and task binding through `Check_Timing`
and `Assess`. The [library report unit](../../../../src/silver_library_reports.adb)
includes the arithmetic slot selection, worker witness scans, reference
checks and application proof callers. The catalogue selection covers
the grammar and token emitter. The unchanged driver interfaces receive
the results of the inspection and report checks. The complete proof
also checks the driver and the rest of the compiler.

The bodies and specifications of all six selections match their
integrated inputs. The earlier reader, ALI, catalogue and report
proofs precede the new assertion inside `Read_Form`. The contract
and the executable tokens stayed fixed. The [input differences](focus-delta.json)
also cover the independent Python checker, driver comments, catalogue
and downstream ALI and report bodies. The selected files for each
earlier proof were already final. The [build comparison](input-comparison.json)
distinguishes generated path bindings and Alire index timestamps from
changes to tracked files. Focused checks have their own session and
solver cache namespace.

## Read_Form repair

The [first full run](first-full-failed.json) on `e29c5d2de1` left the
result equality at `silver_output_profile.adb:9699:27` unproved. The
three unproved XML nodes belong to one obligation. The focused control
`20261217T150158-35413e71d3dd` repeated the timeout under the same
policy. The [diagnosis](read-form-diagnosis.md) found matching goal
checksums on earlier passing runs with different solver inputs. The
cause of the timeouts remains uncertain.

An iteration can return an invalid scan or process the final token
without passing the head of the loop again. The Static assertion after
`Scan_Step` states the remaining suffix equality before either exit.
It retains the original contract and both invariants. The
[comparison](read-form-reconciliation.json) accounts for all 17
original checks, including six relocated sites. The assertion, its
precondition and the successor range check add three sites.
Z3 discharged the focused postcondition. Every focused and full check
has a successful result, even where another solver timed out or
received a signal. The [repair review](repair-review.md) also checks
the unchanged executable behavior and exact source representation.

## Source correspondence and Lean

The original source and reader changed together. Comparing the five
changed token intervals in `silver_output_profile.adb` with the
[reviewed output shape](../../../../proof/Silver/ReviewedOutputShape.lean)
reproduced the 126,507-token sequence before #598. The new assertion
adds 26 tokens. The final 126,533 tokens match the reviewed shape
and generated line certificates. The
[physical reader](../../../../proof/Silver/StaticTaskPhysical.lean)
binds the original package prefix and worker bodies to that inspection.
The [implementation review](implementation-review.md) also checks
source positions, guard arithmetic, queue exclusion and signal ownership.

| Step | Linux run | Result |
| --- | --- | --- |
| Initial output profile | `20261217T005543-3051b7a1c2d6` | 220,762 declarations |
| Reader with regenerated output | `20261217T021215-f2612164140a` | 36 targets, 2,198 modules and 241,509 declarations |
| Original mixed reference lists | `20261217T015234-f19b6ae6688d` | 15,295 declarations |
| Original proof array | `20261217T022254-6bd0b9405719` | 15,234 declarations |
| Before #598 | `20261217T022532-f521f9bd26f7` | All 61 changed targets under `proof/Silver/`, 2,744 modules and 273,591 declarations |
| [Repaired focused check](lean-focused-verified.json) | `20261217T152329-f655ca33f519` | 61 changed targets and four additional source checks, 2,744 modules and 273,586 declarations |

The reader work at `5841d7ac48` entered the implementation at
`83dd73d4c2`. The integrated workspace started with a private copy of
the earlier #419 build cache. The [reader artifact record](lean-seed.json)
records 67 privately copied module sets. Selection included tool hashes,
original Ada inputs, generator and import dependencies, and the actual
generated bytes. The integrated build rehashed dependencies. All 46
generated candidates matched their checked-in counterparts. Both the
focused and complete checks used the same 3,164 shared inputs.
The complete audit also includes the `Silver.lean` import root.

Earlier API experiments in the ALI and semantics checkouts used the
prior output profile to test downstream interfaces. An equal declaration
count on an earlier profile cannot establish source correspondence.
The table uses the current profile for the integrated result. The
independent [reference review](mixed-review.md) and [witness review](implementation-review.md)
cover the two list equivalences. The [run history](runs.json) retains
the failed builds, including the tactic and linter errors before the
successful witness check.
