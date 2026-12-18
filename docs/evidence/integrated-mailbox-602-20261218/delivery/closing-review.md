# Independent closing review of the integrated periodic mailbox

**2026-12-18 UTC · Linux x86-64 · Ready to publish as a reviewed PR.**
I found no remaining blocker in #421 or its five increments, #602–606.
The owner retains the merge decision. After the owner merges this
delivery, #422 assesses Jorvik against the measured costs and remaining
needs. That assessment grants no new language support.

| Review boundary | Commit |
| --- | --- |
| Planning baseline | `7f67ebc12e7cb839214ea8b3e1eb789238be0601` |
| Validated implementation | `d34b71aa4ae70f0bbc3d3b76a5835f05bf783171` |
| Reviewed implementation and evidence | `c9b150d0ae16a3a95e9c38ca5338abe96778c94f` |

The [evidence](README.md) commit is a direct child of the implementation.
Its 23 paths add documentation, reviews and receipts. None intersects
the captured native, Lean or test inputs. The baseline-to-review
whitespace check passed. I matched 3,436 tracked inputs to implementation
Git blobs and their recorded digests. The compiler build and proof
share 2,764 input hashes and twelve tool hashes. The regression compiler
build at `9f4da2cba8` has the same native sources and tests. Its three
recorded installation differences concern generated paths and Alire
settings. The two later Lean changes are in the final proof audit.

## Checks against retained evidence

* I matched all 56 journal entries to the recorded starts, allocations
  and dispositions. Peak concurrent reservations were eight workers on
  disjoint masks. All five [focused native selections](focused.md)
  finished before the complete audits. I matched each selection to
  the implementation sources and compared its checks to the complete
  reports by owner, rule, source and check site, retaining duplicates.
  All 5,112 checks recur in the full total.
* I matched the [full compiler proof](native-full-inventory.json)
  `20261218T153153-3d02fb7df5dd` to its journal, input and provenance
  files, log and all 87 archived and live reports. The forced six-worker
  run used existing sessions and a solver cache. I counted 85 SPARK
  reports covering 1,501 entities in mode `all` and 80 in mode `spec`.
  All 2,483 flow and 21,586 proof checks passed. The skip and assumption
  pragma lists were empty. The 30,913 checks and diagnostics matched
  SARIF by rule, primary site and result classification. All 68,346
  solver groups had a valid result despite eight Alt-Ergo and two Z3
  timeouts on individual attempts.
* I checked the [incremental Lean 4.34.1 run](lean-complete-verified.json)
  `20261218T153020-568471d82fca` against the journal, log and detailed
  receipt. Its 3,165 source inputs match the focused run. I verified
  3,051 workspace inputs including generated certificates and the
  compiled module digests for all 34 changed modules. The focused
  `Silver.PeriodicDelivery` audit includes each of them. Traversing
  imports from `Silver.Audit` reached the same 3,049 modules as the
  full audit log. The fresh audit covered 295,596 declarations using
  only `propext`, `Classical.choice` and `Quot.sound` as foundations.
  No independent kernel replay ran.
* I matched the [unfiltered regression](regression-verified.json)
  `20261218T125952-17edc958f023` to its journal and log, the compiler
  and adapter hashes and 3,444 test inputs. All 1,122 method results
  matched, including the manifest, consumer-first execution and the
  controls for malformed source, reports, Why IDs and ALI records.
  The terminal result was OK with no skips.

## Source, discharge and execution

The [execution review](independent-execution-review.md) and
[correspondence review](independent-correspondence-review.md) apply
to the implementation above. I checked the language and catalogue
against the native role selection and the timed delivery argument.
The original context, declarations, completions and resolved targets
select one timed procedure caller. The optional second worker calls
the entry with empty timing. Either declaration order works. The
singleton and untimed cases retain their own rules. All three original
units share 4,096 bytes and 63 operators. Each action remains checked
over its full declared scalar domains.

Both findings in the [native review](independent-native-review.md)
are resolved. The Python audit at `457af51db8` enforces distinct Why
check IDs across the package after collapsing repetitions of a scalar
term. The Lean changes at `646bf34ff0` preserve both original claim
lists per worker. The successful external census confines the clock
references to the timed caller. The peer's lists recover the entry
predicates alone. The physical delivery theorem retains this result
at the issued package path together with the declaration checks and
five original timing sites. The verified workload precedes the bounded
solver premise. The conclusion reaches a publication request.

The proof still depends on the documented physical reader and storage
premises, authentic decoded observations, faithful generation and
elimination, bounded tool completion, stable files, fixed libraries
and runtime step correspondence. The closed physical witness and trace
uniqueness questions tracked by #542 remain open. No claim of successful
publication I/O follows.

I verified all 48 compressed fixtures by decompressed digest. For each
[linked program](product.md) in `20261218T130129-a521c89f72ea` I matched
35 product hashes and both command logs, the 1,388 source bytes, runtime
inputs, configuration and both ALI phase pairs. I counted 19 flow and
57 proof checks per order. Each package has two declaration witnesses
per worker, five range checks for the producer and one for the entry.
The producer's reference counts are six and twelve. The consumer's
are one and two.

The [runtime review](independent-runtime-review.md) covers the linked
wait and service paths, restricted Jorvik configuration with sequential
elaboration, default priorities, stack requests and report capacity.
The producer delays outside the lock. A queued call served on the
updated state belongs to the consumer even when executed on the
producer's stack. The producer cannot rearm during that service.
At exhaustion an open barrier can permit further visits, or a queued
caller can remain blocked indefinitely. Clock, exclusion, storage and
environment wait assumptions still apply. The silent three-thread
observations ended in external termination after one second. They
establish no receipt, fairness, deadline or macOS result. Output,
additional waiters and independent manual reset remain outside this
delivery. The Rosetta Events assessment correctly keeps its stage.

## Review record

Selected GPT-6.3 Astra Max. Local turn metadata confirms
`gpt-6.3-astra` and `max`. Backend revision and billing were unavailable.
I used guest CPU 2 for read-only inspection of the retained evidence.
I launched no validation, application or build job. The review thread
had no live harness goal.

At the 17:05:51.256 UTC checkpoint, 266 seconds after the 17:01:24.661
start, the session counter reported 3,428,519 input tokens including
3,283,009 cached and 9,638 output tokens. The 3,438,157 total counts
repeated context and excludes final checks and reporting.
