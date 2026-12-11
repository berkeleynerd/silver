# Procedure output and argument effects

## Selection and current status

**Complete on Linux for reviewable delivery, 2026-12-11.** The bounded
procedure runtime-effects fragment is supported on reviewed candidate
`582016eece` in [PR #482](https://github.com/berkeleynerd/silver/pull/482).
The [delivery assurance](#delivery-assurance-and-validation) below records the
complete checkpoint and independent acceptance. All 22 findings #484–#505 have
accepted repair dispositions. Earlier checkpoint sections retain their original
inputs, failures and then-pending work.

After #444's scalar-expression delivery, the owner
[selected #445](session-memory.md#2026-12-04--procedure-output-and-argument-effects-selected)
ahead of protected objects #417, then
[resumed it after the pause](https://github.com/berkeleynerd/silver/commit/dcb6f177aa).
The authorization extends through a reviewable delivery PR; feature merge
remains a separate owner decision. [Milestone 30](https://github.com/berkeleynerd/silver/milestone/30)
contains the four completed implementation/assurance increments below. The
[language](../language.md) and [catalogue](../catalogue/silver.json) describe the
reviewed fragment. No broader procedure or tasking support is claimed.

The user-visible outcome is ordinary procedure extraction: a helper can accept
inputs, print a bounded expression, inspect argument validity or reject input,
and return to its caller without a dummy writable parameter. Output, validity queries and rejection must compose through currently admitted
call chains. Printing
alone does not complete this package. The remaining Ravenscar/Jorvik plan stays
recorded; selecting this batch does not select #446–#458 or tasking implementation.

## Scope and order

| Order | Increment | Completion boundary |
| --- | --- | --- |
| 1 | [#477 Local signatures, output and storage](https://github.com/berkeleynerd/silver/issues/477) | Zero-/input-only Main-local procedures, existing output expressions, shared effect representation, source-derived procedure/entity capacity, full native contracts and source proofs. |
| 2 | [#478 Validity and returning rejection](https://github.com/berkeleynerd/silver/issues/478) | Sound call/path summaries, one actual invocation for values and effects, invalid-shell rejection with no output, guards/loops/later statements and public endpoint consumption. |
| 3 | [#479 Package runtime calls and effects](https://github.com/berkeleynerd/silver/issues/479) | Original package contexts, existing package procedure chains, private-state effects, owned runtime/report origins and revised capacity accounting. |
| 4 | [#480 Shared assurance and delivery](https://github.com/berkeleynerd/silver/issues/480) | Complete applicable native/Lean/source/regression assurance, faithful samples, tutorial, independent review, current-language records and residual accounting. |

Order is #477 → #478 → #479 → #480. Producer/context research and common proof
design can overlap before implementation; each increment needs focused success
and review before the shared expensive checkpoint. A partial increment does not
complete #445 or its full supported identifier.

Zero-formal declarations/calls use Ada's bare form, not empty parentheses.
Input-only signatures preserve current scalar and read-only named Integer-array
inputs. Existing writable modes, declaration-ordered output prefixes, immediate
sequential assignments, named associations, alias exclusions and copy-back
ranges remain covered. Every unused body is still checked over its full declared
domains. Preserve earlier-only calls and finite loops.

Output consumes existing String expression forms where their leaves are visible:
literals, concatenation, grouping and Integer Image of the routine's admitted
scalar expressions/calls. Reusing the consumer does not admit outer Main String
capture or new local String/Character/array objects. Package procedures retain
their existing scalar state/constant visibility. Query and Reject are restricted
to the ordinary procedure statement region and the existing query/predicate
positions; pure functions, closed initializers and output-prefix expressions
keep their current restrictions.

Preserve the current call topology: Main-local procedures call earlier local
procedures; package procedures call earlier package procedures; Main can call
either kind. A new Main-local-to-package edge belongs to #446. No new external
API, String signature/result, effectful function, argument acquisition, early
return, loop exit, task/protected output or Oracle amendment is included.

## Input, effects and operational correspondence

The initial design derives two semantic bits for each completed procedure over
all fitting formal/state tuples and both input-validity cases. The may-output
bit is an upper bound on output calls made on invalid input; the must-reject bit
is a lower bound guaranteeing a Reject event on every invalid invocation. Both
refer only to the invocation's fresh event suffix, never inherited rejection
or prior caller output. An empty Put still counts as an output call/flush.

Definitions retain every native scalar, array, length and nested-call check.
An unconditional printing helper records its conditional invalid-output risk;
caller/Main admission must discharge that risk from source-derived path facts.
An arbitrary Boolean actual/result does not convey an input-validity proof.
Branches and definitely/possibly empty loops must compose may/must in the correct
direction. Reject returns, grants no new validity or length facts and cannot
prevent subsequent statements or output. Failed output and rejection status stay
sticky through later successful operations.

One successful original-source invocation must produce its scalar outputs,
package writes and ordered event suffix together under the caller's actual
immutable argument world. Do not evaluate values with validity forced true and
effects under a different world. Prove run = some(result) and installed-call
lookup agreement explicitly, including zero-output procedures: a totalized
empty-list fallback is not evidence of successful effectful execution. Preserve
current source-derived sequential-prefix equivalence and state/read locality.
Prove fresh-suffix extension under arbitrary incoming history, including each
loop iteration, then append the events in original execution order.

The public selected/single/packed source-assurance paths must consume the new
source-derived call proofs. For argument-shell programs expose both rejection
and absence of every output event on invalid input, then the exact failed status
and empty emitted bytes under the existing external-effect model. Keep original
String bounds, printable-byte checks, complete generated obligations, checked
source gates and every existing explicit trusted-boundary premise. No free
summary table, arbitrary event list or new compilation-preservation assumption
can replace the correspondence argument.

### Existing argument shell and separate source uses

Keep static programs' existing raw-argument behavior. A source-derived call
dependency from Main to a query/Reject operation requires the existing written
First_Or_Default shell; no hidden acquisition is introduced. The conservative
call graph includes resolved calls in checked dead arms and loops. An unused
procedure declaration or a plain with clause alone does not require a shell.
Direct Main argument operations remain confined to the argument form.

Separate lexical runtime imports, actual presence of the argument initializer,
transitive argument dependence and semantic may/must summaries. Each original
unit still needs its own real Ada contexts and full report/library coverage for
unused and unreachable bodies. Main's imports do not grant names in a package.
Names hidden by formals, locals, loops, inaccessible outer objects, the current
procedure or later package signatures must not resolve as runtime operations.
Qualified Silver_IO/Silver_Arguments prefixes need the same actual lexical check.

## Native producer, capacity and report policy

Settle source-derived capacity before enabling shorter signatures/calls. The
current 32-byte-per-procedure reservation is invalidated by a 29-byte earlier-call
wrapper. Re-derive callable/formal/entity metadata bounds and any retained report
allowance while preserving the shared 4,096-byte source, 64-operand and
63-operator limits. No replacement arbitrary limit or capacity expansion beyond
the selected source grammar is assumed.

Pinned original-source probes cover single files, three-unit package programs,
unused/no-effect procedures, Image warnings and overwritten output ghosts.
They must determine exact source-unit/entity ownership, direct/transitive runtime
imports, declaration origins and visible versus qualified ghost spellings.
Accept only producer-backed diagnostics with their complete existing severity,
origin, provenance, suppression and native/SARIF constraints. Mutations must
reject wrong owners, units, spellings, undeclared effects and missing obligations.
Update Ada and Python audit representations and their source/discharge proofs
together. Probe success is discovery evidence, not current Silver admission or
complete implementation assurance.

## Samples and tutorial

- Refactor [Multiplication tables](../samples/rosetta_multiplication_tables.adb)
  to share formatting helpers while preserving all upper-triangle products,
  headings and exact output. Refactor [Tau function](../samples/rosetta_tau_function.adb)
  to an input-only Show helper preserving all 100 inputs and divisor counts.
  Both are existing mappings, so refactoring adds no task count.
- Assess [Logical operations](../rosetta/l/logical-operations/task.wiki) as a new
  faithful mapping with two Boolean inputs and printed and/or/not/xor results,
  exercising all four input pairs. Literal branches suffice without Boolean Image.
  [Leonardo numbers](../rosetta/l/leonardo-numbers/task.wiki) is an optional second
  candidate only if its callable seed/add interface, 25 terms and full declared
  domains are preserved. Do not promise a mapping count before review/validation.
- Do not substitute printing procedures for Short-circuit evaluation's required
  printing Boolean functions, or printed pairs for Two sum's returned index array.
- Add a tutorial lesson showing helper extraction, output continuation and
  returning Reject. Verify every new example's actual output/status. Preserve
  the tutorial's historical macOS evidence separately from new Linux results.

[Stage issue #483](https://github.com/berkeleynerd/silver/issues/483) tracks the
precise identifier `procedure-runtime-effects`, for sequential procedure output,
validity and rejection in this bounded fragment. The reviewed catalogue,
supported identifier, assessor description, task/source records and render agree.
Logical operations moves from Stage 5 to Stage 1 and increases Stage 1 from 94
to 95 mappings; Multiplication tables and Tau remain existing Stage 1 mappings.
The [sample assessment](../rosetta/assessment-procedure-effects-20261204.md)
records task fidelity and exact render evidence. Broad procedures remain
unsupported; the remaining forms below retain their scoped dispositions.

## Remaining forms and dispositions

These are boundaries of this batch, not unfinished portions of its selected
output/query/Reject delivery. Recheck the table against the final implementation
and review findings before closing #445.

| Remaining form or interaction | Disposition |
| --- | --- |
| Main-local calls into package routines; earlier immutable Main/package capture; incoming formals in Main-local initializers; zero-formal local functions and omitted `in` | [#446](https://github.com/berkeleynerd/silver/issues/446) names these frame/call parity forms. |
| Early procedure return, finite-loop exit and all-path output initialization instead of the mandatory prefix | [#447](https://github.com/berkeleynerd/silver/issues/447). Returning Reject remains an ordinary runtime operation, not an early return. |
| Routine-local arrays, writable/returned arrays, aggregate input actuals and read-only element iteration over input arrays | [#450](https://github.com/berkeleynerd/silver/issues/450). This batch retains counted index loops over read-only array formals. |
| Character/fixed-bound String locals and signatures, including package interfaces/state | [#454](https://github.com/berkeleynerd/silver/issues/454). Output expressions do not imply String capture or String parameters. |
| Package-private helper routines/constants/subtypes | [#455](https://github.com/berkeleynerd/silver/issues/455). Runtime imports do not add private declaration forms. |
| Data-only packages, additional bounded application imports and context `use P` | [#457](https://github.com/berkeleynerd/silver/issues/457). Each current program still has at most one original application specification/body. |
| Task/protected-operation output and concurrent ownership | [#421](https://github.com/berkeleynerd/silver/issues/421) includes the output-ownership decision; this batch supplies sequential effects only. |
| Output/query/Reject inside functions, closed initializers or leading output assignments | Deliberately excluded. Retain effect-free expression evaluation and the existing source-derived sequential-prefix equivalence; put ordered external effects in ordinary procedure statements. No effectful-function capability is claimed. |
| Additional argument acquisition, executable package elaboration and runtime contexts on package specifications | Deliberately excluded. One source-written Main acquisition supplies the immutable argument world; effects begin in ordinary bodies after declaration/prefix initialization. |
| General mutable outer capture, grouped/default/overloaded formal signatures, recursion, general while loops and local `use`/renaming | Retain the explicit bounded frame, one-name signature, earlier-only termination and context-only visibility rules. General forms need separate designs; they are not required to extract an input-only or zero-formal procedure. |

The new Rosetta mapping is Logical operations. The optional Leonardo numbers
candidate was not selected for this delivery; Short-circuit evaluation's printing
functions and Two sum's returned array remain outside this procedure-effects
fragment. Existing Multiplication tables and Tau mappings retain their whole
task domains.

## Original validation and execution plan

Use the existing managed runners and eight-CPU guest allocation (0–7 on this
host), including actual process/thread affinity. Preserve warm caches and exact
source/tool inputs. Use a private host-backed temporary directory for large test
fixtures; the December 4 baseline attempt exhausted the overlay backing /tmp.
Start with automatic available workers/threads, reducing dense concurrency only
for measured memory requirements with a recorded resource reason. Do not overlap
native/Lean jobs beyond shared worker or memory headroom.

Before the complete checkpoint, establish focused success for every changed or
new helper's complete native contract and its affected callers, and full-domain
Lean checks for summary laws, invocation success, effects, source readings,
report/capacity claims and public endpoints. Resolve recurring diagnostics before
another expensive attempt. Source pin updates require matching source and
semantic proofs. Preserve failed/interrupted runs and distinguish discovery
experiments from canonical assurance.

The shared final checkpoint requires the complete compiler/runtime native audit,
complete incremental Lean/source/module/axiom check, independently reconciled
regression inventory, faithful sample application proof/build/execution and
Rosetta/tutorial verification on final inputs. Reuse only evidence whose relevant
inputs and scope still match. No cold build, kernel replay or unrelated expensive
rerun is selected by habit. Independent critical review covers all effect/source
joins and invalid-input/failed-output outcomes. Feature support and final issue
closure wait for that evidence; publication is a reviewable PR.

## Delivery assurance and validation

The [independent delivery review](evidence/procedure-runtime-effects-445-20261204/delivery/final-delivery-review.md)
accepts candidate `582016eecea2194f9de16a3a5b88e9bfebcebe8a`, signed at 02:37 UTC
on December 11. It checks the implementation, repaired proof donor `c54005c848`,
regression applicability, original applications/tutorial and exact Rosetta render.
All findings [#484](https://github.com/berkeleynerd/silver/issues/484)–[#505](https://github.com/berkeleynerd/silver/issues/505)
have accepted repair dispositions. The review retains the mapping from each
finding to its repairs and evidence; issue closure follows publication and merge.

- **Complete native:** Linux x86-64 run `20261210T234044-0433087b24bf` passed
  with 2,171 flow and 20,286 proof checks: **22,457 checks**, across 81 units and
  1,436 entities. The source auditor reproduced the complete classifications;
  source/tool inputs, raw reports and provenance were independently matched.
  The run used level 2, all units/checks, warnings/checks as errors, cvc5/Z3/Alt-Ergo,
  a 60-second timeout, four workers on CPUs 0–3 and a 16 MiB stack. The forced
  project pass retained sessions and cached results; cache hits were not measured.
  The repaired Output_Profile containing unit and all changed-helper/caller
  contracts have separate successful focused evidence. [Native receipt](evidence/procedure-runtime-effects-445-20261204/native-project/run.json)
- **Complete Lean and actual source:** Linux x86-64 run
  `20261211T011330-276caae658ab` completed the incremental `Silver.Audit` build
  and fresh warning-as-error audit at 02:35:20 UTC on December 11. Pinned Lean
  4.34.1 covered **2,563 modules and 265,021 declarations**, including private
  and generated declarations. The audit reported exactly `propext`,
  `Classical.choice` and `Quot.sound`. Four Lake workers and four threads per
  Lean process ran on CPUs 4–7. This was an incremental build, with
  `clean_build = false` and `kernel_recheck = null`. Independent comparison
  matched captured inputs, generated certificates, complete module coverage and
  all 15,370 compiled objects/sidecars. [Complete Lean receipt](evidence/procedure-runtime-effects-445-20261204/delivery/record/retained-composewhole1-500.json)
- **All regression methods:** the original 919-method invocation retains its
  historical result of 915 passes and four failures. Independent reconciliation
  accounts for the complete final inventory as **855 applicable original passes,
  seven disjoint application-method passes, and 57 exact-candidate control passes**.
  The last run, `20261211T010359-e1dc2647d707`, passed at candidate `582016eece`,
  including the repaired Compose independence and legacy audit-driver controls.
  The review checks method identities and changed compiler/fixture dependencies;
  the original full run is not represented as a passing rerun.
  [Final control receipt](evidence/procedure-runtime-effects-445-20261204/regression/controls-582016eece.json)
- **Applications, tutorial and Rosetta:** retained run
  `20261205T002040-21835df03729` passed the seven application methods. Its original
  sources, proof/build reports, executables and outputs match the final sample
  and tutorial bytes. Logical operations covers all four Boolean pairs,
  Multiplication tables preserves its 13-line 12-by-12 upper triangle, and Tau
  preserves all 100 inputs. The two tutorial lessons cover ordinary printing
  and returning rejection. The reviewer matched all 1,784 rendered file hashes
  and the twelve-method renderer fixture result. [Sample assessment](../rosetta/assessment-procedure-effects-20261204.md)

The public selected/single/packed theorems retain their source-reader,
interpretation and external-tool premises. Procedure execution produces values,
private writes and ordered events from one invocation under the caller's actual
immutable argument world. Every invalid argument-shell execution rejects, makes
no output call, returns status 1 and emits no bytes. Reject returns to later
statements; a failed output retains failure status. The retained scalar package
grammar itself has an empty event trace, while the physical local/package bodies
supply event-bearing execution. The #505 witness distinguishes valid and invalid
private writes and copy-back while preserving an unrelated sentinel.

The [accepted capacity account](procedure-runtime-effects-report-capacity.md)
uses the 29-byte shortest procedure and 141 local slots under the shared
4,096-byte source bound. Its per-report bound is 264,041,915 bytes, leaving
4,393,541 bytes in the existing 256 MiB buffer. No declared input domain was
narrowed and the Oracle was not amended. The remaining forms table above limits
this delivery explicitly.

This batch ran from the December 4 selection through the December 11 acceptance,
including the December 5–10 owner pause; overlapping checks are not summed into
elapsed delivery time. Earlier sections and the linked receipts preserve failed,
interrupted and repaired attempts. The independent review records the actual
reviewer setting and available usage evidence. Feature merge remains the owner's
separate decision; macOS validation is independent of this Linux checkpoint.

## Initial design and producer evidence

The [retained packet](evidence/procedure-runtime-effects-445-20261204/README.md)
contains the native and operational designs, independent critical design review,
original-source producer probes and the proof-cache transfer identity. The four
experimental probes passed on Linux; they do not establish Silver admission or
feature assurance. The [proposed report envelope](procedure-runtime-effects-report-capacity.md)
uses the new 29-byte procedure bound and includes package output diagnostics.
Its implementation checks and review remain separate from complete assurance.

## Initial round record

| Work | Selected setting | Result/status |
| --- | --- | --- |
| Native interfaces and pinned producer design | GPT-6.2 Astra / Max | Source/report/storage investigation and bounded producer probes; implementation and complete assurance pending. |
| Operational proof and source design | GPT-6.2 Astra / Max | Full-domain suffix/summary and authoritative endpoint obligations mapped; no proof implementation result claimed. |
| Independent critical design review | GPT-6.2 Astra / Max | Design review complete: eight acceptance obligations for fresh suffixes, nonvacuity, loop joins, lexical scope and source endpoints; implementation review remains pending. |
| Scope, samples and tutorial inventory | GPT-6.1 Sol / High | Four increments reconciled; existing mappings distinguished from task-fidelity candidates. |

These are selected subthread settings. Independent runtime model/effort and
elapsed/token/cost telemetry are unavailable. Exact probe/run identities and
actual validation outcomes belong in subsequent evidence records.

## Implementation checkpoint — 2026-12-04

Draft [PR #482](https://github.com/berkeleynerd/silver/pull/482) is published
through native implementation `b250a3310b`. The feature remains unfinished:
the complete source-derived local/package effects, public endpoints, native and
Lean checkpoints, final regression inventory and independent implementation
review are still required. This checkpoint does not change the support labels.

The [focused build and application record](evidence/procedure-runtime-effects-445-20261204/README.md#first-combined-compiler-and-original-applications--2026-12-04)
retains the exact inputs of the passing combined build and seven compiled
applications. The 17 admission methods passed, including 131 short procedures;
the five end-to-end methods passed original-source proof/build/execution,
valid/invalid arguments, output order, returning rejection, package state and
injected output failure. All three selected Rosetta sample outputs matched.
These tests used compiler source `dcb90d3c24`. Final compiler-dependent
regressions must cover the later driver repair. The tutorial's two literal
source blocks and its deliberately unguarded continuation now have a dedicated
native regression method; that method has not yet run.

The five supporting native units passed their complete focused checks:
Names (149), Procedure_Bindings (68), Scalar_Expressions (231), Package_Bindings
(151), and Application_Report_Metadata (109). An initial critical-helper
attempt failed in GNATprove Global generation on an inline conditional inside
a record delta. Naming the base context preserves every overridden field and
the substituted expression; `b250a3310b` contains the repair. The identical
Completed_Effects selector passed as `20261204T091941-c767be617a9d` (3 checks),
the whole driver passed as `20261204T092128-cbc65dc8b6fa` (264), Call_After
passed as `20261204T093547-63cc4141476b` (14), and Procedure_Call passed as
`20261204T093643-61ad6a2ee1f0` (62). Remaining changed-helper/caller and
report-auditor checks precede the complete native checkpoint. The lowering
failure is retained as a failure; it was not a solver-budget exhaustion.

Lean focused work has checked fresh event suffixes, world-indexed invocation
interfaces, operation ownership, native read effects, and zero-formal
declaration/header correspondence. The header source checkpoint
`20261204T092756-69081a660988` passed with a fresh 107,195-declaration axiom
audit. Its scope is the selected header modules, not the entire language.
The earlier broad source attempt compiled the eight Output body token groups
and their assembled certificate, then failed on separate source/model checks;
that attempt remains failed. The implementation still must connect actual
body execution, calls, control flow, source-computed summaries and the public
selected/single/packed endpoints, preserving the existing sequential output
initialization and the same immutable input world for values and effects.

Direct-use selection is being connected separately to its actual source and
the single-file public metadata observations. The driver and report-auditor
ordering retain their existing native proof/review boundary, as described in
[assurance](assurance.md#selected-library-sources-and-evidence); this work does
not claim a new Lean theorem for the entire CLI or filesystem. Final review
must check these native selectors and their policy consumers together with the
source-derived semantic summaries.

Runs use the host's eight-CPU allocation, actual affinity and independent
managed workspaces. Native checks reserve CPUs 0–3. The proof lanes share 4–7;
the temporary selector check uses CPU 5 while main integration uses 4 and the
header/direct-output lane uses 6–7. Counts and per-process threads are bounded
by each grant. These are temporary concurrent allocations, not new defaults.
Native processes use the 16 MiB stack and host-backed temporary storage. The
final checkpoint will reassess the allocation when these focused lanes finish.


## Independent native review and repair checkpoint — 2026-12-04

The [independent native review](reviews/review-procedure-effects-native-e27026366b.md)
examined `e27026366b` against the authorized base. GPT-6.2 Astra at Max was
selected; runtime settings were not independently exposed. Claude's allocation
was unavailable, so this is not a Claude review. It found three report-evidence
blockers and three medium defects. The lead reproduced the first three Python
mutations. No original-source admission or effect counterexample was found.
The review does not replace complete native or Lean validation or the final
independent proof/source review.

| Finding | Tracking | Response at this checkpoint |
| --- | --- | --- |
| F1: runtime claim owner and eliminated Main | [#484](https://github.com/berkeleynerd/silver/issues/484) | Repair owner-specific dependency checks and prove genuine elimination remains accepted. |
| F2: nonexistent runtime postcondition | [#485](https://github.com/berkeleynerd/silver/issues/485) | Reject application POST assumptions for validity and Reject. |
| F3: mandatory runtime witness provenance/file | [#486](https://github.com/berkeleynerd/silver/issues/486) | Require prover evidence from the owning runtime specification. |
| F4: overwrite advisory caller scope | [#487](https://github.com/berkeleynerd/silver/issues/487) | Check eligible owner/order for copy-back and private-state alternatives; preserve genuine scalar target names. |
| F5: manifest sequence types | [#488](https://github.com/berkeleynerd/silver/issues/488) | `969c8f3ece` normalizes Main and package sequences; direct validator check passed. |
| F6: broad source-backed inventory fallback | [#489](https://github.com/berkeleynerd/silver/issues/489) | `d1e8cc9d22` supplies all 97 Main and three package inventories and the maximum-expression audit; inventory checks passed. |

All findings remain open until the repairs, applicable controls and shared
validation are complete. The full manifest execution has not yet been replayed.
The native auditor repair covers its bounded, raw and mixed representations
and the independent Python auditor; historical generic fixtures retain their
explicitly generic scope. No source parser is added to the sample runner.

The whole report-unit attempt `20261204T101407-9b69a61910ad` has no terminal
outcome. At 10:38 UTC its launcher, GNATprove and solver descendants were absent,
and the log ended during flow/proof. Its termination cause was not established.
It provides no passing checkpoint; retained logs and completed caches remain
available. The repaired whole-unit check is required on the new inputs.


## Adapter review and repair validation — 2026-12-04

The [independent adapter review](reviews/review-procedure-effects-adapter-fcc0f8c804.md)
checked `fcc0f8c804` and its caller/source-requirement changes. It found stale
`Body_Context` and `Body_Scan` declaration witnesses; the author corrected them
and the reviewer confirmed their current Ada fields and defaults. No further
issue was found in that static slice. The focused adapter/environment/candidate
run `20261204T110114-af7afe73db24` passed with a fresh 34,139-declaration audit.
Actual-source extraction and physical/public endpoint integration remain
required; candidate render equalities do not establish those joins.

The repaired native build `20261204T104711-7bd4256fe296` passed. Focused complete
checks passed for `Dependencies_OK` (25 checks, `20261204T104845-da174eee24da`)
and `Mixed_Dependencies_From` (41 checks, `20261204T105606-8d7383be29fe`).
The new auditor controls passed all 14 methods in
`20261204T105332-cf3090fc5e42`, including original compiled variables named
`Written_Count` and `Succeeded`. The first legacy cohort
`20261204T105432-3422f9037401` failed because synthetic positives omitted the
now-required Main dependencies. Fixture repair `81aadb4406` preserved the genuine
producer suites; the corrected cohort passed all 124 methods in
`20261204T110057-86efe26cf135`. These are focused results, not the pending
complete native/Lean and original-sample replay checkpoints.


## Independent repair review — 2026-12-04

The [fresh independent repair review](reviews/review-procedure-effects-repairs-81aadb4406.md)
examined native target `81aadb4406`. It confirmed the six original implementation
repairs and independently matched all 97 Main and three package runtime
inventories to their source. It found an inherited allowance for a nonexistent
Main postcondition in both auditors, tracked as [#490](https://github.com/berkeleynerd/silver/issues/490),
and three required full-auditor regression gaps under #485, #486 and #487.
The pinned producer and 185 retained Main reports support the new finding; no
new producer, compiler or proof run was part of that static review.

The response adds the Main POST rejection in both claim and assumption positions,
coherent full-report/SARIF witness controls, and full-route caller/order negatives.
Those repairs and final validation remain pending. The active native proof keeps
its earlier exact inputs until it finishes, preserving its work and caches.

Adapter callers passed `20261204T112932-f9d6ba400003`: structural guards, flow
readers and body libraries, with a fresh 83,279-declaration audit. Commit
`0add32220f` also retains the source-requirement corrections. Authoritative
source extraction and physical/public endpoint completion are still required.

The package metadata source check passed in `20261204T113926-cac9ec15ed04`,
with a fresh 22,184-declaration audit. Commit `808a7b0e7c` checks the current
`Routine.Effects`, `Metadata.Direct_Uses` and `IO_Loaded` declarations and their
defaults. The admission projection already retains the effect summary and direct
uses; `IO_Loaded` is a separate report-policy input unused by these validators
and lookups. This focused result does not establish the pending package-body
installation or public source endpoints.

At 11:47 UTC the active lanes were native report policy on CPUs 0–3,
main/local proof integration on 4 and 7, package runtime proofs on 6, and a
temporary root source check on 5. The actual host reports eight CPUs, and
inspection of existing proof/solver threads found only their assigned masks.
Native processes retain the 16 MiB stack. All runs use host-backed temporary
storage because the overlay containing `/tmp` is full; the repository filesystem
has sufficient space. These allocations are temporary shares of the existing
eight-CPU ceiling, not changes to future automatic worker defaults.

The source run `20261204T114655-aa610d4fe18e` encountered the retained flat
binding proof's obsolete three-field context constructor. The lead stopped
that run after six minutes when inspection also showed its Output_Profile
mirror still contained the redundant assignment removed by native commit
`e27026366b`. Completed objects and the failed/interrupted log remain retained;
no passing result is claimed. The proof worktrees are adopting the native bytes,
not changing the validated native implementation to fit the older witness.
Commit `b3e0f9e5d6` repairs the flat context construction and the scalar package's
complete read-effect specification witness. Both modules compiled in replacement
run `20261204T115403-7d6a7162b2ad`; its two isolated actual-source gates and fresh
audit are still pending at this record. The gates check `Completed_Effects` and
`Call_After` on the native Output_Profile file whose SHA-256 is
`1d937ec24517f79819e9b51f429d9d1edb07caeb8abc04bcb7ade658fcd52e8d`.

Main integration separately passed `20261204T115559-35b0774bc8be` for generic
completed metadata and package-loop transfers (33,221 audited declarations),
and `20261204T115855-701641e03636` for package Main-flow imports and the primary
condition model on those frozen native bytes (77,627 declarations). These
focused checks preserve their recorded scope; package execution, local table
construction, source aggregation and the public endpoints remain in progress.

## Package execution checkpoint — 2026-12-04, 12:40 UTC

The original package output-prefix proof and its initializer/domain callers
passed `20261204T121634-32c58513d8d1`, with a fresh audit of 102,683
declarations. The full original package-body simulation and body domains then
passed `20261204T123358-2c10b377ab3a` (92,040 declarations), recorded in
`c0366ac115`. The intervening native-consumer attempt
`20261204T122803-0149248ca11d` remains failed: it exposed two obsolete Boolean
initial-flow adapters and a closed-reader adapter. The successful simulation
check does not establish the still-pending native-library consumer or either
public source endpoint.

The package successor/table construction passed
`20261204T123037-c781fbef7d81` (80,061 declarations), and the original/reached
package completion contracts passed `20261204T123418-d1a3a6e7fd2b` (80,074).
These focused checks include the original declaration ordinal, procedure
signature, effect summary and private-state footprint. Main/local procedure
construction, package statement/return integration, actual-source aggregation
and the shared complete audit remain open.

The Boolean adapter repair preserves the full context domain. Native
`Initial_Flow` initializes the argument path when either a dynamic argument
exists or procedure effects are enabled; its former Boolean-specific model
ignored the latter flag. The corrected generic model covers both values of
that flag, while ordinary declaration/initializer contexts retain their existing
false value. An independent static review checked all four combinations and
the callers, including preservation of the three trailing context fields in
both native/model conversions. Kernel validation of that repair is still
pending at this checkpoint.

The native report-unit run `20261204T110314-2a774da1fe73` is still active on
its frozen inputs, before the #490 repair. Five individual solver limit results
have a valid sibling proof. A subsequently written `Mixed_Object` goal,
`def'vc.191`, has no valid sibling: all three proof solvers and the separate
counterexample attempt timed out. Its source/contract diagnosis and terminal
check-tree reconciliation are pending. The run is preserved, and no change to
solver budgets or passing native checkpoint is claimed.


## Report-policy diagnosis and callback integration — 2026-12-04

The native report-unit attempt `20261204T110314-2a774da1fe73` finished
**failed** at 12:43:03 UTC after 5,982.225 seconds on pre-#490 inputs
`81aadb4406`. It retained 391 flow records and 3,705 successful proof diagnostics
out of 3,707, with no skipped checks or pragma Assume directives and complete analysis coverage for
all 287 reported entities. The unresolved checks were `Mixed_Object` loop
invariant preservation and `Audit_Normalized_Report`'s `Object_Policy`
postcondition. This is not a passing native checkpoint.

The retained portfolio distinguishes normalized Why3 outcomes from raw solver
outputs. Earlier individual solver failures had successful siblings. At the
second unresolved goal, Why3 classified Alt-Ergo as an unrecognized-answer
failure; cache-key-verified raw output instead records an out-of-memory
exception. Samples for that attempt reached 919,660 KiB resident memory and
19.16 CPU seconds. The two other proof solvers reached their configured CPU
limit without discharging the goal.

A bounded experimental comparison, `20261204T125330-ce33ed4a5d86`, used the
identical cached Alt-Ergo task, one CPU (guest CPU 3), 4,096 MiB and the original
241 CPU-second guard. It ended without a proof at 240.939 CPU seconds
(243.614 elapsed) with SIGKILL and 3,243,440 KiB peak resident memory. Increasing
memory avoided the earlier immediate allocator failure but did not establish
the obligation. This experimental result changes neither the canonical solver
policy nor evidence acceptance.

Repair `f535c81d90` keeps the verified dependency predicates abstract only at
the two failing consumers, preserving their complete contracts, native guards
and policy equalities. Its fresh build `20261204T125841-b36b3880cdc8` passed.
The selected regression cohorts, both complete-helper focused checks, report
unit coverage and final complete audit remain required before delivery.

The generic Boolean declaration/initializer adapters and pure local-function
repair passed `20261204T125235-2d36da84f619`, with 68,153 freshly audited Lean
declarations and all five pertinent files matching the capture. The procedure
callback integration now retains the complete `ApplicationScan` through native
workers; only pure function wrappers project its `BodyScan`. Draft proofs cover
both effect modes and preserve validity observations even when a later
procedure-declaration check rejects. Their focused checks and the complete
physical/public endpoint audit remain pending.


## Focused repair checkpoint — 2026-12-04, 13:48 UTC

Both previously unresolved report checks now have complete-helper successes on
repaired source. `Mixed_Object` passed `20261204T130142-f6731590aeab`
(371.54 seconds; one flow and 56 proof diagnostics). The paired normalized
selector `20261204T131008-33e79a860c51` still failed, so that result was not
promoted to whole-unit success. A subsequent proof cut in
`20261204T132321-69f7d0b595eb` discharged the original normalized-report
postcondition but exposed the original-text dependency equality as its sole
remaining assertion (49 of 50 proof diagnostics passed).

The repair establishes that equality from the existing complete
`Dependencies_OK` contract, over the finite dependency-check modes. The new
static ghost helper `Dependency_Checks_Agree` passed its complete canonical
selector `20261204T133923-646323601c5d` in 65.048 seconds: one flow and
11 proof diagnostics, including its preconditions, quantified postcondition
and invariant preservation. Its repaired caller `Audit_Normalized_Report`
passed `20261204T134138-1912129c36fc` in 193.198 seconds: six flow and
52 proof diagnostics, including the original postcondition and the local
assertion. Both captures use the same native source digest. They cover each
selected entity in analysis-all mode, with no skipped checks or pragma Assume directives. Ordinary modular contract
dependencies remain recorded in the reports.
Neither selector reported a timeout, unrecognized-answer or memory-limit
outcome. The executable object-policy conjunction and accepted-report domain
remain unchanged; the new helper supplies a proved equality, not an axiom or
an additional acceptance premise. Remaining changed callers, report-unit
coverage and the complete native checkpoint are still required.

Final reconciliation of the original failed report-unit run found **25**
cache-key-matched raw out-of-memory attempts (23 Alt-Ergo, two Z3), across
19 source sites. Of these, 24 had a valid sibling proof; only the normalized
postcondition lacked one. This supersedes the interim attribution of 24 raw
attempts. The other originally unresolved invariant was a timeout rather than
an unrescued memory failure. The experimental 4 GiB comparison above remains
separate from the unchanged canonical solver policy.

Focused Lean progress includes the world-aware local procedure and its
reject/footprint/loop leaves (`20261204T125837-ab918e402d0b`, 68,511 audited
declarations), the repaired native-library context (`20261204T130943-dd84f2f02503`,
109,341), and its actual import caller (`20261204T131224-29f7ff65b797`,
109,661). The context proof now uses the existing semantic equality instead of
expanding the whole library; its earlier 841-second failed capture remains
retained. The five closed-frame/statement adapters passed
`20261204T132410-5a7d118530be` (92,012), followed by the physical statement
worker/catalogue group in `20261204T132655-63edf0442e4c` (101,050).
The complete native declaration-validity lemma and its reached-body caller
passed `20261204T134114-a37576b53ec6` (68,850). Factoring its proof over
arbitrary input/ending records removed elaborator expansion without increasing
the heartbeat limit or restricting the domain.

The packed Main typed model passed `20261204T134126-2a2e19b7c135`
(34,716 audited declarations). It retains optional argument-acquisition fallback,
the selected frame's dynamic-argument flag, output/argument footer guards and
the complete returned effect inventories for arbitrary native locals. Its
736 rendered body tokens match an independent lexical check of the frozen
native file. That lexical check is not the pending certified actual-source
gate. The worker integration also derives the absence of an argument from the
actual specification tables, rather than adding an endpoint assumption.

These are focused checks, not complete delivery assurance. The Main and package
semantic consumers, physical worker chain, certified source aggregation,
public endpoints, full native/Lean checkpoints and final regression/sample
applicability remain in progress. New packed-footer precedence controls are
being added before final acceptance. PR #482 remains a draft; findings
#484–#490 remain open pending complete verification and independent acceptance.

The host detects eight CPUs. Running jobs retain disjoint affinity masks:
native 0–3, packed-shell proofs 4, certified source 5, package proofs 6 and Main
proofs 7. A 13:44 UTC inspection of live threads found no affinity exceptions;
approximately 56 GiB of memory remained available. Cache transfers between
proof workspaces are recorded separately from the fresh rehash and axiom audit.


## Independent report-acceptance review — 2026-12-04

The [independent critical review](reviews/review-procedure-report-acceptance-7359502f7d.md)
pins `7359502f7d` and its exact native/Python input hashes. It confirms the
seven original counterexamples are repaired in code and independently accepts
the quantified ghost helper's proof design. It found two additional medium
policy defects: selected-runtime SPARK/SARIF witnesses need matching original
owners, URIs and proved classifications; and an application Effects claim must
not reference a runtime Post or AoRTE predicate that the pinned producer cannot
emit in that position. Both corrections are required before acceptance.

The review is static and read-only. It does not replace the outstanding
complete native/Lean/source checkpoint or final application/sample replay.
The low evidence-wording correction distinguishes empty skip/pragma-assume
fields from the ordinary modular dependency rules actually recorded. No
finding permits weakening source correspondence, obligation coverage or the
original declared domains.


## Source and policy integration checkpoint — 2026-12-04, 14:24 UTC

Draft PR #482 now contains the two report-policy corrections through
`1baf057332`. The #486 follow-up compares the three mandatory selected-runtime
SPARK/SARIF witnesses using their exact original specification URI, logical
owner, coordinates and producer success classification. The new
[#491](https://github.com/berkeleynerd/silver/issues/491) correction carries the
caller Effects predicate through the bounded, executable and raw traversals;
under that predicate, runtime assumptions must themselves be Effects. The
combined controls passed all 140 methods in `20261204T141307-841cdab3700d`.
The affected complete-helper/caller proofs and independent correction review
are still in progress. Earlier native results retain their original source
attribution.

The frozen actual-source run `20261204T115403-7d6a7162b2ad` passed, including
all eight Output body line certificates, their assembled certificate, scalar
flow binding and expression shapes, scalar read effects, completed procedure
effects and primitive-operation lookup. Its fresh focused axiom audit checked
109,829 declarations. The last two gates are retained in `4d49effbb7`; final
authoritative aggregation and public endpoint validation remain required. The
source certificate uses Output_Profile SHA-256
`1d937ec24517f79819e9b51f429d9d1edb07caeb8abc04bcb7ade658fcd52e8d`.

The complete assignment and conditional-guard models passed
`20261204T142013-f8c8eea872a2` with 60,573 audited declarations. Counted headers
now carry all three read-effect fields from the incoming scan and both bounds;
`20261204T141617-8e7f83ccab71` passed 50,913 declarations. Its seven direct
semantic callers passed `20261204T142124-cb19c587f2f1` with 94,499 declarations,
preserving the original footprint domain. Their corresponding physical loop
and application source models remain under focused verification.

These checkpoints do not establish complete delivery assurance. The physical
scanner/public endpoint joins, final native and Lean checkpoints, complete
regression applicability, samples/tutorial/Rosetta and critical acceptance
remain outstanding. The eight-CPU shared ceiling remains in force.


The [independent correction review](reviews/review-procedure-report-repairs-1baf057332.md)
accepts both report-policy repairs at `1baf057332`, confirms the 140-method
managed run's source and binary fingerprints, and preserves the earlier
#484–#490 implementation dispositions. It found no further code defect in that
scope. Its acceptance remains separate from the outstanding complete native,
public Lean/source and final application/sample validation.


## Packed integration review and required repair — 2026-12-04

The [independent packed/source review](reviews/review-procedure-packed-effects-e20c166e5a.md)
found a substantive missing field in the argument helper's Lean model. Native
`Argument_At` marks the successful acquisition in `Direct_Uses`; the canonical
function, success relation and typed source expression omitted that update.
The native implementation is unchanged and already records the bit. Repairing
the full input-set-preserving update, its helper/source equations and both
public Main consumers is required #479 delivery work. No complete
correspondence claim is made while that omission remains. The reviewer also
identified two stale ordinary conditional token witnesses.

The [reviewed working-tree snapshot](evidence/procedure-runtime-effects-445-20261204/packed-integration-review-inputs.json)
retains all 18 inspected file bytes and hashes on base `e20c166e5a`. The active
focused run completed the actual application-statement source check, but failed
on two loop-record syntax errors and the separately repaired application join.
Those failures remain recorded. The next focused run checks the repaired loop
record and ordinary/package render witnesses; complete physical/source and
endpoint checks follow the argument-effect repair.

## Lexical selection and source-witness checkpoint — 2026-12-04

The [retained run packets](evidence/procedure-runtime-effects-445-20261204/packed-lexical-source-retention.json)
preserve both the failed integration and its subsequent focused corrections:

- `20261204T142229-660b6db0900c` failed on the loop record layout and
  application join. Its application-statement source target compiled, but the
  run did not produce a successful focused audit.
- `20261204T143230-ec267d5f167a` passed the complete application conditional
  joins and source arms, plus the original argument-object token recognizer;
  its fresh audit checked 63,530 declarations.
- `20261204T143829-d09c33487940` passed the corrected loop source tree,
  ordinary conditional rendering and package completion candidate, with a
  fresh audit of 99,495 declarations. The completion candidate matches the
  existing correct renderer's 1,565 native tokens. Full counted-bound reads
  and all five loop effect-field copies remain explicit.
- `20261204T144132-fd65a02d9a29` passed the lexical separation of ordinary
  declarations from the successful argument header, including both qualified
  and bare acquisition spellings, and the single Main public selector chain;
  its fresh audit checked 100,439 declarations.

These are incremental focused checks, with Lake rehash and a fresh axiom
audit; they are not clean builds or kernel replay of every retained module.
The Argument_At operation-bit repair, explicit public invalid-input outcome
conclusions, physical scanner integration and complete delivery checkpoints
remain in progress.

## Generic binding correspondence review — 2026-12-04

The [independent argument repair review](reviews/review-procedure-argument-binding-e64b35e743.md)
accepts the local acquisition and packed fallback equations but identifies a
required generic binding repair, tracked in [#492](https://github.com/berkeleynerd/silver/issues/492).
Ada carries an initializer's validity-query observation into the unit's direct
operation inventory; the reviewed generic Lean helper and active text initializer
adapters omitted it. The implementation team confirmed the mismatch and is repairing
the full-domain model, typed source tree and affected physical callers under #479.
The draft capability remains incomplete. Focused checks, independent acceptance
and the final source audit must cover both query values and arbitrary incoming
operation masks before delivery; a query-false premise cannot replace this work.

The subsequent [generic binding repair peer review](reviews/review-generic-binding-repair-0667a06a76.md)
accepts the inspected full-operand model, typed source tree, text declaration
equations and original-read recovery through `0667a06a76`. It identifies no
new material generic finding. Its retained focused audit does not cover the
complete physical adapters or actual-token aggregate; those checks, the
public source endpoints and final independent acceptance remain outstanding.

## Packed source and initializer correspondence review — 2026-12-04

The [independent packed-source review](reviews/review-packed-procedure-effects-577b6e5483.md)
traced optional argument acquisition, actual procedure slots and full declared
domains, conditional and loop effect transfers, Main's footer and the public
invalid-input outcome. It found no additional defect in those inspected paths.
This was a static pre-integration review, not a complete validation result.

The remaining finding, [#493](https://github.com/berkeleynerd/silver/issues/493),
requires primitive and array declarations to retain each original initializer's
validity observation in the complete successor state. The Boolean initializer
source gate also needs its current cursor-and-reads result rather than the
removed cursor-only helper. This extends the initializer repair alongside
#492's generic Character/String binding work. Neither finding is deferred.
The repair must preserve all incoming unrelated operation bits, derive queries
from parsed operands and nested actuals, handle both component orders and
failing aggregate suffixes, and reach the active public source endpoints.
Focused checks, independent acceptance and the complete applicable delivery
checks remain required; the draft is not yet supported.

The subsequent [array repair peer review](reviews/review-array-initializer-observations-137267f8b6.md)
accepts the inspected accumulation and full Boolean-result design, including
arbitrary incoming operation sets and failing suffixes. It also identified the
stale candidate header/selector corrected with the model. Focused kernel and
complete public/source validation remain pending; this is not final delivery
acceptance.

## Initializer observation focused validation — 2026-12-04

The [retained packets](evidence/procedure-runtime-effects-445-20261204/initializer-observations-retention.json)
preserve the logs, input inventories and fresh audit results for the following
repair checks. Their [scope and timing summary](evidence/procedure-runtime-effects-445-20261204/initializer-observations-focus.json)
distinguishes successful, failed and interrupted runs. All ran on Linux x86-64
within the shared eight-CPU allocation, using retained matching objects and a
fresh selected-import axiom audit. These are partial checks, not a clean build,
kernel replay of every object or complete capability validation.

| Run | Selected result |
| --- | --- |
| `20261204T171145-e5e291220714` | Generic binding equations, helper equations, legality and original text declaration rows passed; 429 audited modules, 43,816 declarations. |
| `20261204T171855-0d9eda8e44b0` | Integer/Boolean source declaration successors and cumulative closed-frame invariant passed; 518 modules, 43,886 declarations. |
| `20261204T172316-25db1d2d1d16` | Native Integer/Boolean declaration adapters passed; 842 modules, 67,405 declarations. The six-file primitive slice is `611a7cfdac`. |
| `20261204T172707-86e2c8045bef` | Array component accumulation and array-prefix successor passed; 380 modules, 37,411 declarations. The two-file correction is `3d480cb064`; selected source and mirror hashes were verified against its capture. |
| `20261204T173102-f51e54e0771f` | Complete native text guards, original Character/String specs, headers and bodies, generic binding source and argument/object adapters passed; 907 audited modules, 165,511 declarations. The physical packet is `c416003f77`. |

Array run `20261204T170150-02dbbedf3ed1` contained a malformed multiline
record update and an unsimplified concrete operation-constructor comparison.
After both fixes were prepared, the lead superseded the run at 1,479 seconds,
preserving its log and completed objects. It is recorded as interrupted, not
successful. The smaller array check above passed both repairs without changing
native source, theorem domains or operation-preservation claims. Text run
`20261204T171607-40e03e213296` failed on two geometry-projection proof steps;
its successful authoritative-token builds were reused in the subsequent fresh
audit. The failed run remains failed.

The full array model/reader/worker source chain, remaining Main/package callers,
combined physical/public endpoints, independent repair acceptance and complete
#480 checks remain outstanding. #492 and #493 remain open through delivery;
none of these focused results makes the draft feature supported.

## Joined initializer checkpoint — 2026-12-04, 18:18 UTC

The initializer [run summary](evidence/procedure-runtime-effects-445-20261204/initializer-observations-focus.json)
and [retained packets](evidence/procedure-runtime-effects-445-20261204/initializer-observations-retention.json)
now include the full Character/String installations, array reader/worker chain
and combined physical callers. These focused checks use matching retained
objects and a fresh imported-declaration audit; they do not establish complete
feature assurance.

| Run | Checked scope and result |
| --- | --- |
| `20261204T173956-eab95d0e13fe` | Character installation, Main operands and condition routing: 951 modules / 77,476 declarations. |
| `20261204T174319-f7a5da080297` | Complete text declaration worker: 1,003 modules / 79,611 declarations. |
| `20261204T175436-52788002a2eb` | Primitive source gates and retained routine callers: 1,146 modules / 186,509 declarations. |
| `20261204T175630-39b37bc84e19` | Array models, full readers, workers and physical object: 854 modules / 67,868 declarations. |
| `20261204T181719-edf61d6a5524` | Eight joined object/operand/package/worker targets: 1,112 modules / 97,984 declarations. |

The array reader proof uses the existing cursor/query pair equality directly
(`6628bbc995`), and the joined physical correction exposes the original cursor
and recovered operand projections (`e824eb481d`). Neither changes a native
contract, admitted domain or operation-preservation claim. The prior array
dependency attempt `20261204T172919-4f4d14fc4c7a` was interrupted after exposing
a stale text dependency. Array attempt `20261204T173902-c0b8e427f6b9` and joined
attempt `20261204T180057-ffb40730e901` failed on proof-expression rewrites. All
three logs and outcomes remain retained separately from the passing reruns.

The original array source gate, public selected/single/packed consumers,
independent combined proof review and complete native/Lean/regression checkpoints
remain pending at this checkpoint. #492 and #493 remain open. The native report,
caller, catalogue and original-application results are recorded separately in
the [native replay packet](evidence/procedure-runtime-effects-445-20261204/README.md#report-callers-catalogue-and-original-application-replay-on-december-4).

## Independent combined proof review — 2026-12-04

The [independent Astra Max review](reviews/review-procedure-effects-11821764cf.md)
examined exact combined snapshot `11821764cf`: delivery `a8c1a03d00` outside
`proof/`, with proof snapshot `7f21110c2a`. It accepts the inspected invocation,
sequential output-prefix, initializer-observation and invalid-input arguments,
subject to the outstanding source/public and complete checks. It found three
required repairs, all accepted for this delivery:

- [#494](https://github.com/berkeleynerd/silver/issues/494): the active worker
  interpretation still uses the old dispatcher interface, and one source record
  construction omits its required declaration equality. Main owns the caller
  repair; both need successful elaboration through the public consumers.
- [#495](https://github.com/berkeleynerd/silver/issues/495): the new basic guard
  trees need recursive Ada grammar checks, and the completed-effects tree needs
  a check that its local is unavailable in its own initializer. The five-file
  repair `52f2ae327f` has independent source acceptance, including negative and
  positive controls; its focused and consuming source checks remain pending.
- [#496](https://github.com/berkeleynerd/silver/issues/496): Effects assumptions
  must refer to callee Effects for owned and imported application procedures as
  well as the runtime targets already covered by #491. Native/Python repair
  `a3a06a4276` and paired controls have [independent source acceptance](reviews/review-procedure-effects-496-a3a06a4276.md)
  and await applicable executable/proof verification. The unchanged
  Output_Profile containing-unit run continues.

The review did not run proofs, solvers, builds or tests, and it did not claim
complete validation. These findings remain open through delivery. No current
incorrect native output was demonstrated, and no Oracle or admitted-domain
change is part of the repairs. The initial report and later repair follow-ups
retain their separate targets and evidence scopes.

## Original array source check — 2026-12-04, 18:39 UTC

Run `20261204T175738-6bb2b9e2088a` passed the original
`ComposeBooleanArraySourceCandidate` and `OutputSourceBridge` targets, then
freshly audited 160,712 declarations from 891 modules. Its build took 2,477.776
seconds and its audit 17.537 seconds on guest CPUs 4–5, within the shared
eight-CPU allocation. The [acceptance receipt](evidence/procedure-runtime-effects-445-20261204/array-source-acceptance.json)
records captured native/source/mirror/tool comparisons, required model/reader/
worker imports and the three permitted foundations. The
[retained run packet](evidence/procedure-runtime-effects-445-20261204/initializer-observations-retention.json)
preserves the complete log and audit evidence. This was an incremental build,
not a fresh kernel replay of every imported object.

The independent reviewer checked the receipt and the eight selected source
hashes against both the frozen combined review and the joined proof tree.
Matching-object reuse in Main will be followed by its own rehash and audit.
The authoritative Compose aggregation, public endpoints and complete validation
remain required; this focused success alone does not close #493 or #480.

## Structural-control model check — 2026-12-04, 18:42 UTC

The independently reviewed five-file repair `52f2ae327f` passed focused run
`20261204T184102-686a9b8c973c` for `ScalarOutputBasicDispatch` and
`ProcedureCompletedEffects`, including the positive/negative grammar and scope
controls. The [retained result](evidence/procedure-runtime-effects-445-20261204/structural-guards-models-495.json)
records a fresh audit of 49,767 declarations, exact captured/mirrored repair
bytes and cache-transfer provenance. Matching artifacts from 548 source modules
were copied into an isolated workspace with before/after digest checks; changed
modules and a regenerated-certificate mismatch were excluded from that copy.
The managed check rehashed dependencies and performed its own fresh audit.

The source-record constructors and public aggregation still need their Main
checks. This focused success and the independent source acceptance do not close
#494, #495 or #480. Guest CPUs 4–5 were released after the terminal result for
the native report repair's rebuild, executable controls and focused contracts.

## Packed package-body source gap — 2026-12-04, 18:46 UTC

The public integration run `20261204T182106-2d34c6df17f2` failed, retaining
its successful dependency builds. One failure exposed a substantive package-body
entry mismatch in the selected source proof. The
[independent follow-up](reviews/review-package-body-context-11821764cf.md)
traces it to the packed endpoint and accepts
[#497](https://github.com/berkeleynerd/silver/issues/497) as a required blocker
for original-source correspondence. The original review missed this fourth
finding; its three-finding report remains historical and is not silently revised.

Native `Package_Body_At` consumes the body's context clauses, starts the package
header after them, changes the globals' context anchor, and records `IO_Loaded`
after the package name matches. The old typed tree and operational unit entry
omit these steps. A retained original package beginning with a `with` clause
distinguishes the behaviors. No native execution defect was shown.

A dedicated Astra Max subthread owns the package-unit model, typed source and
supporting import/simulation/domain proofs; Main retains the physical/public
callers. The repair must preserve every partial metadata result, model the I/O
observation consumed by package reporting, and pass focused full-domain and
source checks plus independent review. Neither a token-only change nor a new
assumption completes this requirement. Native verification continues on its
unchanged implementation while this proof repair proceeds.

## Public integration diagnostics — 2026-12-04, 18:58 UTC

The [two retained integration attempts](evidence/procedure-runtime-effects-445-20261204/joined-public-attempts.json)
preserve their exact captured inputs, full diagnostics and failed outcomes.
The first, `20261204T182106-2d34c6df17f2`, exposed the package-body context gap
above along with stale worker interfaces, projections and source constructors.
Its build took 1,477.4 seconds, including successful source dependencies that
remain available for reuse. The narrower seven-target follow-up,
`20261204T185109-17757dddb238`, failed after a 429.284-second build in the
closed-procedure worker and packed-callee installation proofs. It did not
produce a successful selected audit.

Main is diagnosing those remaining obligations before another focused attempt,
while the separate package-unit subthread repairs #497's semantic/source chain.
Neither failed attempt changes the native implementation or justifies a weaker
proof domain. The final source and whole-project checkpoints wait for the
shared foundations to stabilize.

## Worker and package-context focused repairs — 2026-12-04, 19:21 UTC

The [retained focused attempts](evidence/procedure-runtime-effects-445-20261204/worker-package-focused-attempts.json)
include two successful audits, their source identities and the preceding failed
or interrupted attempts. The six-file worker repair `a1629c8745` passed
`20261204T191141-b237e21f3ef9`: 1,538 modules and 109,800 declarations, with
a 21.717-second build and 6.431-second fresh audit. It repairs the full procedure
scan/cursor interface, pure-prefix observation, Integer operand fields and
packed-callee optional-result argument. This check predates the package-context
integration and is not a complete public-endpoint result.

The nine-file package-context core `b3bdc9122d` passed
`20261204T191255-fb4658b02673`: 329 modules and 31,391 declarations, with a
9.542-second build and 6.804-second fresh audit. It covers the context-aware
unit model, typed-tree simulation and totality, including early failure states.
Both successful audits report only the standard three foundations. Captured
source hashes match the respective repair commits; the receipts also check the
workspace copies used by Lean. Interpreted import/domain checks, the original
package-body source gate, outside callers and the combined public endpoints
remain pending.

The first package-core attempt failed on an unused simplification argument.
The next hit two deterministic 200,000-heartbeat elaboration limits in
`ApplicationPackageBodyEntry`; this was neither a native solver failure nor
host memory exhaustion. Explicit cursor/context specialization and reduced
unfolding repaired it without weakening the domain or adding an assumption.
An initial interpreted-import attempt was deliberately interrupted after
135.653 seconds to incorporate Main's already-checked namespace and structural
prerequisites; its completed objects were retained for the matching continuation.
These focused runs used guest CPUs 6–7, with two workers and two threads per
Lean process, while the native jobs retained their other six CPUs.

## Independent checked-repair acceptance — 2026-12-04, 19:35 UTC

The [independent follow-up](reviews/review-checked-package-worker-b021da8761.md)
accepts the nine-file package-context core and six-file worker repair on their
respective focused Linux checks. It independently compares the complete native
package-body token fragment, both early returns, both loops, the full procedure
scan and the native package-report consumer. No new defect or added assumption
was identified.

The report also inspects all 16 Main caller drafts in immutable snapshot
`b021da8761bcadff1b80390f8a8a42c51136bbc5`, recording each file hash. The draft
public packed result now carries the original context observation through the
same accepted package metadata used by the report consumer. These source
arguments still require successful interpreted-import, original-source and
public-caller checks. The complete delivery audits remain pending, including
synchronization of final native and auditor inputs into the warm proof workspace.
This is scoped repair acceptance, not feature completion or merge readiness.

## Zero-formal metadata source contract — 2026-12-04, 19:46 UTC

Final source preflight found a further required correspondence repair,
[#498](https://github.com/berkeleynerd/silver/issues/498), in the active procedure
metadata-append contract witness. The native helper permits zero formals with
a zero first-formal offset, otherwise requiring a bounded positive formal
window. Its Lean header expectation and compact character/token witnesses
still demand a positive formal count. The lead independently corroborated the
[mismatching headers on the immutable reviewed snapshot](evidence/procedure-runtime-effects-445-20261204/metadata-append-source-mismatch-498.json).
The exact source equality cannot hold on those inputs.

The current semantic `ValidSignature` and metadata-preservation proof already
cover both branches; no native runtime defect was demonstrated. Main proof
integration owns the source witness and its full-domain linkage. Focused
original-source checking, independent repair acceptance and the complete
audit remain required. The earlier scoped review did not inspect this header
and its acceptance is not widened retroactively. Native and package checks
continue on their unchanged inputs.

The adjacent `Procedure_Body_At` forward-header witness also retained an
unconditional positive first-formal restriction. Its native contract permits
zero, matching the current typed contract and semantic proof. This second
mismatch is included in #498 and the same retained comparison. Main's bounded
preflight covers 34 active token selections across 16 adjacent helpers. The
three-file repair reuses the current body signature/aspects and links the
metadata helper to `append_valid` over both formal-window cases and arbitrary
effect summaries. Its focused Lean and independent repair checks remain pending.

## Interpreted package success and metadata repair review — 2026-12-04

The [interpreted package audit](evidence/procedure-runtime-effects-445-20261204/package-context-imported-497.json)
`20261204T191811-3e843959d308` passed at 19:52 UTC: 1,251 modules and
110,293 declarations, with the standard three foundations. Its build took
2,005.4 seconds and its fresh audit 6.357 seconds. The retained captured and
workspace hashes for all 14 affected imported modules match the independently
reviewed snapshot. The check covers imported unit execution, totality, frame
domains and accepted metadata. The original package-body source gate is a
separate subsequent run; public callers and complete assurance remain pending.

The [independent #498 repair review](reviews/review-metadata-append-498-33d32aac1d.md)
accepts candidate `33d32aac1d` on static inspection. Both repaired complete
headers match native Ada. The helper argument covers the zero sentinel with
an existing parameter pool and arbitrary bounded positive windows, preserving
every effect summary. The physical caller uses the signature from the completed
scan and returns that same append. No new premise or defect was found. Its
focused source and complete audit checks remain pending.

Preflight also found an omitted audit import for the existing
`ProcedureDeclarationHeaderSource` witness. Commit `6ea8b39ff1` adds only that
import; the static graph now reaches all 2,555 project modules. The witness's
earlier focused success does not settle its changed transitive inputs, so it
joins the current source cohort before the complete audit. The regression
proof snapshot `b4c32456a8` combines these two commits with the 16 unchanged
reviewed caller drafts. Native validation retains its newer compiler, auditor,
test and sample bytes when using that proof snapshot.

The [repaired Report containing-unit record](https://github.com/berkeleynerd/silver/blob/400aad9d3f/docs/evidence/procedure-runtime-effects-445-20261204/report-repair-496/README.md)
records 288 entities, 393 proved flow checks and 3,726 proof checks. This closes
that focused unit, not the complete native checkpoint. Output_Profile remains
active; the released CPU share is available for the final executable and
regression work. The privately prepared Rosetta render and 12 fixtures passed;
its proposed one-mapping gain remains unpromoted pending complete assurance.

## Original package-body source accepted — 2026-12-04

The [original-source gate](evidence/procedure-runtime-effects-445-20261204/package-context-source-497.json)
passed as `20261204T200224-b719ddef8b52`: 821 modules and 172,847 declarations,
with only the standard three foundations. It checks the complete 626-token
native `Package_Body_At` fragment, the typed renderer, the selected original
context-reader call, both loops and the early returns. The checked source bytes
match `e9908c4ca5`, joined into Main as `8514c38aac`.

The preceding attempt `20261204T195435-4f7eda26c2fa` is retained as failed.
It compiled its dependencies but lacked the explicit object-language type
argument before `.readContext` in the source record's callback equality. The
one-line correction supplies that type index; source tokens, domains and
semantic premises are unchanged. Main reused the successful dependency
objects, and the checked donor is now idle for its verified cache transfer.
Public caller checks, the #498 source repair and the complete combined audit
still remain. The one-line delta from the regression proof snapshot is
recorded for final test applicability review.

## Physical caller and original-source checks accepted — 2026-12-04

The [joined focused check](evidence/procedure-runtime-effects-445-20261204/physical-callers-source-498.json)
`20261204T202659-6a147a8ca4b7` passed at 20:28 UTC: 1,585 modules and
211,386 declarations, with only `propext`, `Classical.choice` and `Quot.sound`.
It covers the physical package caller, procedure metadata/signature source gates,
the complete package-declaration source checks and the initializer Main process.
The #498 repair and the previously omitted header witness are included. The
run used two workers and two Lean threads on guest CPUs 6–7; build and fresh
audit took 20.900 and 12.205 seconds respectively.

Two preceding failed attempts remain in the same record. The first compiled
the original-source gates but failed in the package caller's argument-flag and
declaration proofs. A short retry left one closed Boolean decision unresolved.
Commit `cc540561ca` supplies that decision explicitly and exposes the let-bound
argument frame before rewriting. It changes two proof terms in one file; theorem
statements, native source and declared domains are unchanged. This later delta
requires explicit regression applicability review against the running suite.
Public selected/single/packed endpoint checks and the complete combined audit
remain outstanding.

## Full regression environment repair — 2026-12-04

The [retained interruption and recovery](https://github.com/berkeleynerd/silver/blob/d5e47d46de/docs/evidence/procedure-runtime-effects-445-20261204/README.md#interrupted-full-regression-on-december-4)
records `20261204T200010-e77078485edb` as interrupted, with 108 explicit passes,
five error-bearing identities and one identity active when stopped. Its temporary
projects were under the real checkout, so Git discovery selected the shared live
run registry. The native and Lean proofs kept their original leases and continued.

The two representative runner fixtures passed in
`20261204T202311-e6d27e23e8cf` after moving temporary projects to a private,
host-backed `/tmp` mount outside Git discovery. The complete 919-identity suite
restarted as `20261204T202354-e9f5ec42573c`, with a 16 MiB stack and guest CPUs
0, 1, 4 and 5. Its snapshot `6ac52eef78` has exactly the `d0e42408c6` proof tree,
the current #496 native/auditor/test inputs and the same 1,784 rendered Rosetta
hashes. It remains a running check, not final regression coverage.

## Public package context review and native equality diagnosis — 2026-12-04

The [independent public-endpoint review](reviews/review-procedure-public-dbe8e83b3b.md)
of immutable candidate `dbe8e83b3b` found
[#499](https://github.com/berkeleynerd/silver/issues/499). The native package
completion correctly enables procedure effects for a procedure's statement
range, after its closed output/local initialization. Some physical proof workers
and their exported reader contracts still select the closed context for that
statement range. The existing `P.Show` fixture distinguishes the two readings.
The implementation lead and review lead independently corroborated the mismatch.
The repair must carry the kind-selected body context through every affected
reader and worker, retaining closed initializers and function-only return.

That review accepts the inspected package metadata/report-context path, local
metadata append, selected/single invalid-input argument and `cc540561ca` proof
terms on static evidence. It does not accept the packed endpoint, and it ran no
proofs or tests. The separate public build also exposed two elaboration failures;
compiled dependencies do not constitute a successful audit. All complete
assurance and final repair acceptance remain pending.

The [native diagnostic packet](https://github.com/berkeleynerd/silver/blob/5a8fb7fa19/docs/evidence/procedure-runtime-effects-445-20261204/parser-effect-equality/README.md)
retains two unresolved roots observed during the still-running Output_Profile
unit: `Same_Parser_Procedure_Items` and its reverse parser-state lemma. Their
source bodies match the earlier successful version, but procedure signatures
now contain two nested operation sets. The current query compares element
values without supplying the inner representation-equality facts needed for
the outer logical equality. A repair using existing checked set-equality
helpers is under independent design review before focused validation.

The packet distinguishes canonical Why3 outcomes from actual sampled prover
responses. The 60-second, 1,000 MB policy recorded timeout/unknown/out-of-memory
outcomes; retained Alt-Ergo responses report out of memory even where Why3
classified the attempt as timeout. These are different views of the same
attempts. Host RAM was not exhausted. No budget increase, assumption, domain
restriction or successful native checkpoint is claimed by this diagnostic.

## Context and dependency repair review — 2026-12-04

The [independent #499 follow-up](reviews/review-procedure-context-499-21b7ccbb17.md)
accepts the three-file candidate `21b7ccbb17` on static inspection. The source
scanner and public physical-worker inventory now use the original routine
kind for post-prefix execution. Closed output initialization and function-only
return retain their native modes. The `P.Show` witness now agrees in both
readings. Focused elaboration and joined endpoint validation remain required.

The full regression also found
[#500](https://github.com/berkeleynerd/silver/issues/500): completed-effect
source expectations imported a mathematical fact from a module containing
authoritative Names source checks. This brought a certificate into the
otherwise source-independent candidate. The one-file repair `2eeb08debc`
uses the existing source-free set facts, retaining the complete postcondition,
renderer and both authoritative Names joins. The unchanged candidate-isolation
and authoritative-join tests passed locally. The
[independent review](reviews/review-procedure-source-boundary-500-2eeb08debc.md)
accepts the repair statically; its Lean check and the final combined audit remain
pending. No false source equality was demonstrated by this dependency defect.

The [preceding public attempts](evidence/procedure-runtime-effects-445-20261204/public-caller-failed-attempts.json)
retain the failed `20261204T203013-0df7d04dcb9d` build and the narrow
`20261204T204434-2873a1ce2724` retry. Their failures were a packed-declaration
rewrite under let bindings and a deterministic 200,000-heartbeat conversion
in the returned argument flag. Neither produced a fresh audit. These are Lean
elaboration limits and proof-term repairs, separate from the native solver
outcomes and the substantive context/source-dependency findings above.

## Checked public repair and final source join — 2026-12-04

The [final #499 repair review](reviews/review-procedure-context-499-ab89452d4b.md)
accepts the closed preappend flow proof and function-return projection, retaining
every original source fact and public premise. The
[retained focused/public evidence](evidence/procedure-runtime-effects-445-20261204/checked-public-and-source-boundary.json)
records these successful Linux checks and their preceding failed attempts:

| Check | Run | Audited modules / declarations |
| --- | --- | --- |
| Complete physical package worker targets | `20261204T210804-06e5b1e2f0c2` | 1,836 / 220,401 |
| Five public consumer targets | `20261204T211059-a71ab18ebf88` | 1,921 / 222,020 |
| Source-free completed effects and actual Names operation check | `20261204T211230-24d5f18a59de` | 192 / 24,849 |
| Five public targets without Output_Profile source/pin dependencies | `20261204T211423-bb9da5cf6c81` | 1,800 / 125,587 |

The worker check used a captured mixed snapshot: all four repaired files match
`ab89452d4b`, but one other imported module contains the later argument-flag
proof. Against `db3e1ecf61`, its sole captured difference is outside its audited
imports. All 2,665 captured source hashes of the subsequent public check match
`db3e1ecf61`; the #500 check matches `8de1e88129`. The receipts retain those
comparisons rather than attributing the first check to an untested full commit.
These focused checks used the earlier native output body and are not the final
joined source audit.

The [native source-refresh review](reviews/review-procedure-equality-source-4b565f0623.md)
matches all 210 added tokens to the two checked ghost edits. It independently
reproduces all nine generated OutputBody modules and verifies the unchanged
append-wrapper source gates. The
[five complete native helper/caller checks](https://github.com/berkeleynerd/silver/blob/2f0b2b4174/docs/evidence/procedure-runtime-effects-445-20261204/parser-effect-equality/README.md)
passed under the unchanged canonical limits. The earlier append body-line
selection remains recorded as a failed managed audit; the corrected declaration
selection passed all 11 checks.

Immutable joined donor `ec337d9df7` contains those final native, reviewed pin and
certificate bytes together with #499, #500 and the public term repairs. Its proof
tree is `b90f1eaca8c7087aeaf68412df5fdd69dc34b3fa`. The final original-source
endpoint and separate procedure-header witness are now checking on that donor;
the complete all-module audit follows. Regression and original-application
reconciliation use the same proof tree with the reviewed test corrections and
prepared Rosetta data. Complete native and Lean assurance and final coverage
are still outstanding.

## Combined source review and body-equality repair — 2026-12-04

The [combined independent review](reviews/review-procedure-combined-ec337d9df7.md)
verified that joined snapshot `ec337d9df7` preserves the reviewed #484–#500
repairs, the public premises and the source-candidate independence boundary.
It found a further blocker,
[#501](https://github.com/berkeleynerd/silver/issues/501), in a retained
body-equality source model. The implementing proof agent independently confirmed
the defect. This snapshot has no completed whole-project assurance claim.

The [counterexamples and exact source path](reviews/review-body-equality-501-ec337d9df7.md)
show that the old comparison omits the added read flags, operation sets and
invalid-output flag. Arbitrary raw records differing in those fields can compare
equal in that model. Its rendered helper and assertion sequence also disagree
with the actual native source. The application-lift theorem similarly drops
arbitrary incoming watched/query flags. The repair must preserve all current
native fields, the unrestricted domains and the original source gates. The
associated `Same_Read_Effect` source expectation also needs its new validity-query
field; this belongs to the same complete callee correspondence.

Separately, the frozen original Output_Profile unit exposed an unproved
`Lemma_Body_Equality` root. Its retained solver query asks for logical equality
of the nested `Read_Effect` record after Ada equality supplies its field and
state-cell equalities. The candidate adds two Static assertions matching the
already proved sibling condition helper, with unchanged runtime behavior and
contract domains. It has not yet passed its complete focused native check.
The active original runs retain their frozen inputs; the subsequent complete
audit and final regression continuation wait for the repaired joined snapshot.
Final native, Lean/source, regression applicability and independent repair
acceptance remain required before support promotion.

## Body-equality focused acceptance — 2026-12-04, 22:38 UTC

The [independent repair review](reviews/review-body-equality-501-repair.md)
accepts the complete read/body comparison, five ordered ghost steps,
arbitrary-field application lift and corrected single-file statement caller.
The final narrow candidate preserves the shared foundation files unchanged;
its application theorem states the full record directly. The dormant-bound
regression now covers arbitrary values of all five effect fields. No declared
domain, public premise or source check was weakened.

The [canonical native helper check](https://github.com/berkeleynerd/silver/blob/3e13be4ccb96c46eb89e3ff92a874ef1ecdf5508/docs/evidence/procedure-runtime-effects-445-20261204/body-read-equality-501/README.md)
passed as `20261204T223313-cd9140f24188`: one complete entity, one flow check
and eight proof checks in 41.51 seconds, including both new assertions and
the original postcondition. Its native source is the reviewed `4ec6211852`,
published byte-identically at `f583528426`, under unchanged canonical limits.
The running original unit retains its own earlier source and unresolved roots.

The [retained model-check attempts](evidence/procedure-runtime-effects-445-20261204/body-equality-501-model-attempts.json)
record `20261204T223646-9614afe7dd4a` passing six focused model/caller targets
at `13dca4dc76`: 1,411 modules, 109,053 declarations and only the three standard
foundations. All 2,665 captured source hashes match that commit. The preceding
`223511` attempt failed before audit because an old regression witness still
supplied eight fields to the thirteen-field raw record; its corrected theorem
and complete failed log are retained.

Original-source attempt `20261204T212251-48b5b46f9911` remains interrupted,
with its two actual single-file adapter type errors preserved. Before stopping,
it completed all eight reusable line certificates (seven fresh, one cached)
and the matching text-worker fragment, which took 713 seconds. The record
retains its source/parity evidence, both log streams and the inventory of 153
cache artifacts preserved on the host. This is retained useful compilation,
not a successful original-source audit. The new original-source/caller run
uses the checked repair; complete native and Lean assurance, final regression
reconciliation and delivery acceptance remain outstanding.

## Original record checks and retained Sequence repair — 2026-12-04

Original-source run `20261204T223827-d88289ea728e` compiled the final ordered
Output_Profile certificate and the complete #501 body-equality source chapter,
but its `ProcedureNameSourceChecks` comparison failed: the expected
`Checked_Actual.Reads` declaration still named the earlier state-set type and
default. The actual Ada uses the complete scalar read effect. The run remains
active on its frozen inputs while independent source computations finish; those
completed modules do not constitute a successful original-source audit.

The [independent record review](reviews/review-checked-actual-051d8a1b48.md)
confirmed that the current payload, row installation, sibling checks and physical
callers already retain the full state mask and both independent observation
flags. It accepts candidate `051d8a1b48` on static inspection: the complete
declaration now agrees with the original source, and explicit nested-record
round trips, defaults, producer equations and installation/guard laws connect it
to the existing flat model for arbitrary inputs. The source gate consumes the
already checked scalar read-effect type and operations. This is a #479/#480
source-witness correction; no native behavior change was needed.

A broader source review found
[#502](https://github.com/berkeleynerd/silver/issues/502). The retained
`Sequence.Native.Context` omitted `ParserState.directUses`, so extracting its
context and body lost that field. Its positional reconstruction no longer
elaborates against the extended parser record. Merely supplying an empty set
would not repair the unrestricted round-trip theorem: two scans differing in
one direct-operation bit would have the same extracted pair. `SameContext` and
its projection consumers also omitted the field. The current operational
`Predicate.Adapter` is a separate route and preserves the original operation
set. This finding blocks the complete module audit; it is not an admitted
runtime counterexample.

The [independent #502 repair review](reviews/review-sequence-direct-uses-502-ab844752e7.md)
accepts the six-file candidate `ab844752e7` on static inspection. The retained
Sequence context and preservation proofs now carry all five arbitrary operation
bits, retaining the universal round-trip statement and adding a distinguishing
witness for any chosen bit. The complete parser-state declaration and both
initial/invalid aggregates agree with the original Ada, including their generated
lexical witnesses. The default-state law is source-independent; authoritative
Names evidence remains in the actual source bridge. A transient authoritative
import in an uncommitted draft was removed before acceptance, preserving #500's
candidate boundary. Both reviews were selected as GPT-6.2 Astra at Max; runtime
model/effort telemetry was not independently exposed.

Private validation join `6a5709a7585b` has the same proof, native and script
trees as `ab844752e7`, including the earlier record correction. Native inputs
are unchanged. Focused full-domain checks must cover the retained Sequence
chain, including `Silver.SequenceModel`, the record conversion and the actual
parser/declaration source gates before public and whole-project validation.
Those checks, the complete native audit, final test/compiler applicability and
combined delivery acceptance remain outstanding. #502 stays open until the
completing commit reaches main; feature merge remains a separate owner decision.

## Focused record repairs and remaining runtime-name models — 2026-12-05

The [retained four-attempt packet](evidence/procedure-runtime-effects-445-20261204/parser-source-model-attempts.json)
records the original-source interruption, one failed focused attempt and two
successful focused checks. Each compressed artifact has both compressed and
original-content hashes; the wrapper and managed logs remain separate streams.
The captured inputs match the named immutable commits.

| Focused check | Run | Commit | Audited modules / declarations |
| --- | --- | --- | --- |
| Full retained Sequence chain, checked-argument record and declaration-token witness | `20261204T235328-0fb3bbf172ec` | `9e0ca21fa4` | 628 / 55,606 |
| Analysis record, accepted package result and final admission guard | `20261204T235527-9bc33893da53` | `fdcc21d653` | 1,266 / 110,343 |

Both audits permit only `propext`, `Classical.choice` and `Quot.sound` and used
two workers/threads on guest CPUs 6–7. The first focused attempt failed on a
let-bound distinguishing witness and excessive definitional reduction of a
fixed-width mask. Commit `9e0ca21fa4` changes only the two proof terms, exposing
the let and selecting the required definitions explicitly; the theorem
statements and domains are unchanged. No resource limit was raised.

The [independent analysis-record review](reviews/review-analysis-record-fdcc21d653.md)
accepts the complete 67-token `Analysis_Result` declaration and invalid default,
including both Main operation sets and `Main_IO_Loaded`. Its model and actual
package-Main producer already retained those fields. The repair adds explicit
accepted-result, final-guard and invalid-result laws and the original record
witness. It remains a #479/#480 correction, with actual-source/public validation
outstanding.

The [runtime-name review](reviews/review-compose-runtime-names-ab844752e7.md)
identified two further semantic blockers. In
[#503](https://github.com/berkeleynerd/silver/issues/503), the native successful
subtype declaration updates runtime-package prefix hiding, while the Compose
model omitted it. `subtype Silver_Arguments is Integer range 0 .. 1;` with
`Arguments => False` distinguishes the two results. `Silver_IO` is globally
forbidden and is not the reachable witness. The
[base repair check](evidence/procedure-runtime-effects-445-20261204/subtype-base-503.json)
passed five model/tree targets at `ed4e0a7bdc`: 163 modules and 24,552 declarations,
including the reachable declaration and an arbitrary complete-state equation.
Broader source/caller validation and independent repair acceptance remain.

In [#504](https://github.com/berkeleynerd/silver/issues/504), the retained
no-user-calls primary theorem omits the current operand mask and disagrees with
the physical validity reader when procedure effects permit queries without
Main argument acquisition. Qualified-prefix hiding supplies another distinction.
The old Compose `Call_After` body/header expectations also require reconciliation
with the current context-aware lookup. The initial independent reviewer is now
authoring this separate repair and cannot independently accept that implementation.
A fresh reviewer must assess the combined result before integrated validation.
Neither finding claims an admitted runtime counterexample or authorizes a
narrower language/domain.

Run `223827` ended interrupted at 23:50:39 UTC with wrapper status 130 and its
lease released. It retains four actual errors: the checked-argument record,
old call renderer, subtype declaration renderer and parser-state record. The
remaining workers depended on the superseded semantic definitions. Eighteen
completed modules and earlier line certificates were retained in 442 cache
artifact entries; the incomplete predicate source candidate is not a success.
The [intermediate applicability comparison](evidence/procedure-runtime-effects-445-20261204/compiled-applicability-ed4e0a7bdc.json)
finds 14 of 26 compilation scopes unchanged at `ed4e0a7bdc`, including the eight
line modules and ordered certificate. The body-equality source chapter and
earlier text-worker fragment now have changed dependencies and require
revalidation. Applicability must be checked again against the final #504 join.

The original full regression's 64-part dynamic String case passed in about
2 hours 21 minutes within its three-hour deadline. The suite remains active.
After its actual terminal, the final native build, compiler/adapter comparison
and seven original-application methods may proceed on unchanged native inputs
while proof repairs continue. The 40 proof/source-sensitive controls remain
gated on the final proof donor; every later delta still requires independent
applicability review. Complete native, actual-source/public and whole-project
Lean assurance, final regression reconciliation and delivery acceptance remain
pending. No feature support or merge is promoted by these focused successes.

## Runtime-context continuation — 2026-12-05

The [first broader subtype check](evidence/procedure-runtime-effects-445-20261204/subtype-physical-prior-503.json)
on `41af6f0270` ended with failure in `ScalarWorkerStaticBounds` at 00:23 UTC.
Its newly added theorem used an unqualified result type, causing field-projection
errors. The complete Compose helper equations and the preceding model targets
built, but the failed invocation is not a successful focused audit. The packet
retains the managed log, wrapper log, terminal outcome and all 2,667 captured
input comparisons. The successor uses the explicit physical result type and
accounts for canonical invalid state as well as successful prefix updates.

The #504 repair also reaches condition readability: a closed package procedure
frame can permit runtime effects, so `ClosedFunctionContext` alone cannot justify
an effect-free validity expression. The repair must preserve the general frame
result and derive effect-free specializations from the actual routine kind.
Complete primary results, read effects, recursive operand masks and physical
source contracts remain in the focused and independent review scope. No native
source or supported-domain reduction is part of this repair.

The [#502 parser-record focus](evidence/procedure-runtime-effects-445-20261204/parser-record-502.json)
passed at `c5be72471a`, run `20261205T002410-566ead7ff201`: 10 modules and
538 declarations, with only the three standard foundations. Both the complete
reviewed record and character-token witness are covered; the original Ada
binding and initial/invalid aggregate gates remain pending. The 2,668 captured
inputs match the immutable donor. The
[first #504 lower-layer attempt](evidence/procedure-runtime-effects-445-20261204/lookup-lower-first-504.json)
failed because a new local identifier used Lean's reserved keyword `prefix`.
That failed attempt is retained separately from its corrected successor;
it supplies no successful audit credit.

## Regression terminal and final-native applications — 2026-12-05

The [isolated full-suite record](evidence/procedure-runtime-effects-445-20261204/regression/isolated-6ac52eef78.json)
preserves the actual terminal at 00:16:53 UTC: 919 distinct methods, 915 passing
and four failing. Unittest reports five failures because the source-dependency
method has two failing subtests. The four methods cover the candidate's
authoritative-source dependency, argument-context imports, a package advisory
fixture and String-assignment context imports. The last failure is an obsolete
expectation that a plain unused `Silver_Arguments` import must be rejected;
the selected language explicitly permits it without acquiring arguments.
Corrections must retain the negative query/rejection/acquisition controls and
pass their reruns. The 17-member archive, wrapper status and complete identity
inventory were independently checked against their hashes. This remains a
failed full run, not final regression coverage.

The [rebuilt application packet](evidence/procedure-runtime-effects-445-20261204/executable-parser-repair/execution.json)
records build `20261205T001742-01c7f3e05083` and application retry
`20261205T002040-21835df03729` on `a7ffe5a784`. All seven application methods
passed in 97.344 seconds, with ten native program workspaces, 51 unit reports
and 56 Image workspaces. They used four workers on CPUs 0, 1, 4 and 5 and a
16 MiB stack. The first attempt failed during setup because its evidence
directory did not exist; its seven setup errors and logs remain separate.
Root verified the successful terminal, all 1,034 application-archive member
hashes, and the 16 setup/retry and 23 compiler-comparison artifact hashes.

The Image adapter and 42 of 44 compiler object files match the earlier full-suite
build. `silver_output_profile.o` and the binder object differ, so executable
applicability still needs its explicit comparison and independent acceptance.
The final proof-sensitive controls now include at least 41 methods and remain
gated on the stable proof donor. Later proof-only changes require reviewed
applicability; complete native, source/public Lean, whole-project audit and final
delivery acceptance are still pending.

## Bounded lookup and original-source checks — 2026-12-05

The [corrected lookup/condition focus](evidence/procedure-runtime-effects-445-20261204/lookup-primary-warnings-and-success-504.json)
passed six targets at `a150b41efc`, run `20261205T002809-2cd546709a91`:
142 modules and 15,538 declarations. It covers context extraction, projected
lookup, condition admission, readings, soundness and validity. The preceding
attempt failed on three unused simplifier arguments under warnings-as-errors;
both attempts retain their exact outcomes and captured inputs.

The [bounded original-source focus](evidence/procedure-runtime-effects-445-20261204/parser-defaults-subtype-lookup-503.json)
passed at `76525ea73d`, run `20261205T003109-7bba5c212d8b`: 147 modules and
98,312 declarations. Its four targets cover the parser record/defaults,
independent typed operation-lookup candidate, original lookup source and subtype
source equality. Both audits use only `propext`, `Classical.choice` and
`Quot.sound`; each packet matches all 2,668 captured inputs to its immutable
donor. The source focus used six workers/threads on CPUs 0, 1, 4, 5, 6 and 7
after the application lease released. The original native proof retains CPUs
2 and 3.

These successes predate the broader closed-frame/package repair. Its combined
review target is `5a6772647a`, followed by `dab7b06d6f`, which adds the standalone
qualified-validity witness to the complete audit imports. A fresh GPT-6.2 Astra
reviewer at selected Max effort is inspecting the combined change independently
of its authors. Complete focused contracts, independent repair acceptance and
final original-source/public/whole-project validation remain required. No
public endpoint or complete capability acceptance follows from the two bounded
successes above.

## Independent context review and requested pause — 2026-12-05

The [fresh independent review](reviews/review-procedure-context-5a6772647a.md)
accepts the subtype-state, complete-lookup, validity-read and routine-kind-index
designs at `5a6772647a` with the Audit-import correction `dab7b06d6f`, subject to
their remaining focused checks. It identifies blocker
[#505](https://github.com/berkeleynerd/silver/issues/505): retained package
execution discards the caller's argument world and evaluates validity-sensitive
Boolean assignments, guards and actuals at `true`. For a mutable package Boolean
`G`, `G := Silver_Arguments.Input_Is_Valid;` therefore writes the wrong value
on an invalid input world. The checked retained evaluator makes the same error.
The separate current physical package executor uses the actual world; the review
does not claim that the compiled program misbehaves. The retained source claim
still requires repair through execution, installed/nested calls, application
adapters, copied outputs, private state and locality. No domain reduction or
fixed-validity premise is permitted.

The reviewer selected GPT-6.2 Astra at Max and inspected the source for
5 minutes 38 seconds, excluding report writing; independent runtime settings
and token/cost telemetry were unavailable. Main Proof independently corroborated
the world-erasure path. Integrated verification remains held. The later
three-file `57ea92b57f` corrects witness elaboration, a lookup-bound derivation
and a parenthesis; it is committed but unvalidated and outside that review's
accepted scope. It contains no #505 semantic repair.

The [installed-compiler comparison](evidence/procedure-runtime-effects-445-20261204/executable-parser-repair/compiler-diagnostics.json)
accounts for all changed instructions and allocated data in the retained old
and rebuilt compiler pair. It distinguishes shifted diagnostic locations and
data references from executable behavior; it does not cover separately built
fixture compilers or establish final per-test applicability. The
[proposed final control inventory](evidence/procedure-runtime-effects-445-20261204/regression/proposed-final-controls.json)
now has 56 distinct methods: the earlier 40, the additional String-assignment
failure, and 15 further private-fixture consumers. The seven successful
application methods are disjoint. The new String-assignment fixture correction
at `34d7db08f0` still needs its managed rerun, and the final selection needs
independent reconciliation against the eventual proof donor.

The owner requested a pause after current agent tasks finish, recorded on main
through [PR #506](https://github.com/berkeleynerd/silver/pull/506). Current checks
retain their frozen inputs and terminal observers. No new repair or validation
run starts, including #505. Draft PR #482 preserves the authored checkpoint;
new language support, complete assurance and feature merge remain pending.

The [last in-flight Lean batch](evidence/procedure-runtime-effects-445-20261204/closed-frame-grammar-504-paused.json)
ended with failure on frozen `dab7b06d6f`, run
`20261205T003850-f6cd2c554525`, after 586.98 seconds. All 2,669 captured inputs
match that donor. The six failed modules are `PredicateQualifiedValidity`,
`ProcedureNameConditionCursors`, `PredicateNativeModel`,
`ComposeBooleanArrayTrace`, `PredicateFunctionCallMeaning` and
`PackageDefinitions`. The later `57ea92b57f` addresses only the first three and
has not been rerun. The remaining errors concern two changed frame conclusions
and the package signature's routine-kind projection, in addition to #505's
semantic repair. These are retained elaboration/type diagnostics, not a passed
audit or observed resource-exhaustion failure. No new validation run was launched
after the pause request.

## December 10 resumption and focused Lean results

The owner resumed #445 after the reboot. The native runner selected the repaired
Output_Profile for its containing-unit check. Its December 5 predecessor ended
with three unproved checks on the earlier source. The retained packet includes
the raw report, source, and individual Why3 sessions. [Original native terminal](evidence/procedure-runtime-effects-445-20261204/native-containing-recovery/original-terminal.json) · [Resume decision on main](https://github.com/berkeleynerd/silver/commit/dcb6f177aa)

On Linux, the five-target #504 check at `b289dac73e` passed over 242 modules and
26,543 declarations. The concrete qualification witness checks both successful
calls at cursor 24, their end at 55, opposite flow refinements, and rejection
for both masks and a hidden package. The function-frame and Boolean initializer
proofs reduce the capability bit in the contexts constructed by their readers.
The next check at `032d77f5fe` passed `PredicateGrammar` and `FunctionBodySource`
over 357 modules and 29,907 declarations. Its proofs carry prefix hiding through
the name scan and preserve the caller's procedure permission through a counted
loop. Both focused audits reported only `propext`, `Classical.choice` and
`Quot.sound`. The packet retains the five preceding unsuccessful attempts with
their diagnostics, and matches each run's 2,669 captured inputs to its commit.
[Focused run evidence](evidence/procedure-runtime-effects-445-20261204/focused-resume-504.json)

At this focused checkpoint, the retained package-execution repair for #505,
its independent review and the complete assurance checkpoints were in progress.
The completed delivery account above supersedes that status.
