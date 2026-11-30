# Bounded library packages assessment — 2026-11-22

This assessment selects **Include a file** (cached revision 412843) and
**Queue/Definition** (412985) as newly enabled tasks for [#416](https://github.com/berkeleynerd/silver/issues/416).
The [capability record](../docs/bounded-library-packages.md) defines the precise
fragment and separates complete language assurance, application checks and
scoped reviews. This isolated final delivery candidate has complete native/Lean
assurance, a successful current build and independently accepted complete
regression/sample coverage. Final deterministic rendering and all 12 Rosetta
tests passed; independent closing reconciliation accepted exact candidate
`bfe6f52743`. The [verbatim verdict](../docs/evidence/bounded-library-packages-416-20261129/final-rosetta/closing-review.original.md.gz)
records its precise readiness/evidence scope.

## Include a file

The cached task asks: “Demonstrate the language's ability to include source code
from other files.” Its Ada example uses a `with` clause and qualified package
calls. It does not require the imported code itself to perform output, a
parameterless procedure, preprocessing, or textual source substitution.

The three-file [sample](../samples/rosetta_include_a_file/main.adb) imports
`Included`. Its [specification](../samples/rosetta_include_a_file/included.ads)
exports the subtype `Digit` (0 through 9) and `Twice`. Its separate
[body](../samples/rosetta_include_a_file/included.adb) returns `(Value + Value)`.
Main calls `Included.Twice (4)` and prints the returned value. The result is 8;
the exact expected output is ` 8` followed by LF, including Integer Image's
leading space. For every declared input, the sum lies in 0 through 18 and fits
the declared Integer result. This arithmetic observation explains the example;
complete compiler and language assurance remain separate requirements.

This driver needs the precise `bounded-library-packages` fragment and the
existing `integer-image` operation. Its package subtype and function belong to
the new fragment; the Main-local `scalar-functions` identifier would not
describe their scope. There is no author-written contract or proof annotation.
The compiler must retain the original three files through proof and compilation,
audit the package as well as Main, and execute the result against the manifest.

The existing 2026-10-15 assessment selected Claude Sonnet 5.5 at medium effort.
Its original `assessed`, `revision`, `rubric`, `tier`, `model` and `effort` fields
remain unchanged in the prepared metadata. The previous approach put output in a parameterless package
procedure; the selected calculation keeps output in Main while satisfying the
same file-inclusion requirement. The original record has no later `review`
object to replace.

## Queue/Definition

The cached task requires FIFO `push`, `pop` and `empty` operations, and a handled
attempt to pop an empty queue. It does not require unbounded storage, a container
library, an array representation or multiple queue instances. The previous
2026-10-15 assessment selected a bounded circular-array/record design; its
original Sonnet 5.5 medium attribution remains part of the task's provenance.
The new sample changes the implementation representation, not the FIFO behavior.

The [two-cell queue](../samples/rosetta_queue_definition/main.adb) has a public
[scalar interface](../samples/rosetta_queue_definition/queue.ads) and private
[storage](../samples/rosetta_queue_definition/queue.adb): two initialized
`Element` cells (0 through 99) and a count (0 through 2). Push appends when there
is room. Pop returns the oldest cell and shifts the second cell when needed.
A full push reports `Added = False` and leaves the queue unchanged; an empty pop
reports `Present = False`, initializes the output to zero and leaves the queue
empty. The Boolean `Empty` function observes the count. No package arrays or
private types are assumed.

An independent list interpretation of the driver is:
`[] → [11] → [11,22] → [11,22] → [22] → [22,33] → [33] → [] → []`.
The third push is visibly full, successful pops return 11, 22 and 33 in insertion
order, and the final pop is visibly empty. The manifest additionally checks the
initial and final `Empty` queries. Its seven output lines are `initially empty`,
`queue full`, ` 11`, ` 22`, ` 33`, `queue empty`, and `finally empty`, each with LF.
This is a bounded FIFO implementation, rather than a fixed transcript: both
operations accept the complete declared input/state domains. All three original units passed the focused compile, proof audit and execution
control recorded below. At that November 22 focused checkpoint, complete
feature assurance remained pending; the [live final-evidence section](#delivery-evidence--2026-11-29)
records the subsequent complete native/Lean passes and remaining delivery gates.

The native implementation author checked that this design fits the selected
scalar-package rules; that check is an implementing-team scope review, not
independent proof evidence. This is the second selected mapping in the prepared
bounded fragment; complete regression coverage is accepted and publication
has independent concrete-candidate closing acceptance.

## Package-state driver and other candidates

The separate [counter sample](../samples/package_counter/main.adb) exercises
private initialized state, zero-formal operations and repeated calls. Its reset
sets the counter to zero; twelve guarded increments saturate at nine; the getter
returns nine. The expected output is ` 9` followed by LF. This is a language
composition example, not an additional Rosetta task mapping.

The following cached tasks were checked against their actual requirements:

| Task | Disposition for this increment |
| --- | --- |
| Modulinos (405829) | Its central requirement is executing a main function only when the module is run directly. The selected package-plus-separate-Main example does not demonstrate that dual interface; leave its mapping pending. |
| Executable library (414191) | Requires the same library to run directly, a second client executable, and the specified hailstone interface/results. This increment does not supply those interfaces or the full required algorithm. |
| Singleton (413229) | Requires a class with one instance and operations on its non-static members. A private scalar package counter alone does not establish that interface. |
| Return multiple values; Primality by trial division | Already have faithful supported callable mappings. Repackaging them would illustrate packages but would not gain a new task. Preserve their current mappings and review provenance. |

Broad `packages` includes private types and remains unsupported. The isolated
delivery has exactly two Stage 1 gains, accepted by independent closing
reconciliation.

## Delivery checkpoint

Focused sample admission, original-unit proof/report audit, compilation and
execution passed in managed run `20261122T145120-239737bbbf95`. The
[retained packet](../docs/evidence/bounded-library-packages-416-20261122/initial-samples/README.md)
records the exact three-file snapshots and expected outputs for both Rosetta
drivers and the counter. This exercises the implementation; it does not replace
complete language assurance.

### Delivery evidence — 2026-11-29

Only `bounded-library-packages` is added to the supported list. The assessor's
precise scope and admission/display entries and these two task records agree;
broad `packages` remains unsupported. Original October 15 assessment fields and
the November 22 assessment/review attribution below are retained. The November 28
task/source review is separate from this delivery reconciliation and from
independent proof and inventory reviews. The counter remains a composition
example rather than a third task gain.

Complete Linux x86_64 native run `20261129T043024-b45e098e3922` passed all
21,878 checks across 81 units and the strict audit of 83 reports, real outer zero.
The [retained summary](../docs/evidence/bounded-library-packages-416-20261128/native-driver-repair/20261129T043024-b45e098e3922/summary.json)
distinguishes its warm session/cache reuse from earlier failed attempts.
Complete incremental Lean/provenance run `20261129T042410-aab88f744c07` passed a
fresh whole-project module/axiom audit: 1,669 modules and 219,642 declarations,
permitted foundations only. The [accepted repair/complete Lean packet](../docs/evidence/bounded-library-packages-416-20261129/final-chain-repair/README.md)
retains source correspondence, exact inputs and independent proof reviews. No
clean build or independent kernel replay is claimed.

The [current build and original complete regression record](../docs/evidence/bounded-library-packages-416-20261129/final-regressions/README.md)
retain build `20261129T131445-1d2be3609aff` (passed) and complete test attempt
`20261129T131503-f46328209465` (817 tests, 816 passes and one test-fixture error,
real outer one). The fixture forced a zero generator threshold; its existing
budget calculation divided by that threshold. The minimal [test-only repair](../docs/evidence/bounded-library-packages-416-20261129/certificate-fixture-repair/README.md)
uses one for both forced paths, preserving all kernel controls and watchdogs.
Complete affected-file run `20261129T154245-222e07bdd870` passed all 17 methods.
[Independent complete-inventory acceptance](../docs/evidence/bounded-library-packages-416-20261129/final-regressions/coverage-acceptance.original.md.gz)
accounts for 800 unchanged retained passes plus 17 fresh passes: all 817 literal
IDs (808 normalized), with none uncovered, failing or skipped. The original full
attempt remains failed, and the complete native/Lean evidence remains applicable.

The fresh manifest method passed all 95 programs and 158 primary/argument cases,
including these two drivers and the counter. It checks original specification,
body and Main bytes through application proof and build, complete package/Main
reports and byte-exact outputs. The maximum dynamic-expression method also
passed. These sample results exercise the universal/source argument rather than
replace it. Primary integration independently matched all 1,779 Lean source
inputs, 154 tracked native inputs and fourteen tool executables; frozen test
inputs and the current compiler binary stayed unchanged during the full attempt.

[Final Rosetta validation](../docs/evidence/bounded-library-packages-416-20261129/final-rosetta/README.md)
passed: render `20261129T155437-19923a8b5bef` and all 12 existing tests in
`20261129T155515-ff34cc089f27` (4.650 seconds), one worker on CPU 7. Include a
file is rank 41 and Queue/Definition rank 93 in Stage 1 (91 to 93 mappings;
44 stages overall). Independent closing reconciliation accepted exact candidate
`bfe6f52743`, including final complete coverage of 788 retained passes, 17 fresh
certificate-file passes and 12 fresh Rosetta-file passes. Stage #425 records
Stage 1/In review; the issue remains open until authorized merge. [#425](https://github.com/berkeleynerd/silver/issues/425)
and the feature/finding issues stay open until an authorized merge; no successor
or feature merge is authorized.

The integration lead reread the cached task texts and Include a file's Ada
example, compared the selected sources and independently derived their output.
The repository's selected lead tier is GPT-6 Astra Extra High; live runtime
model/effort and token/cost measurements are not independently exposed. This is
an implementing-team task assessment, not an external review or a proof result.

## November 28 task/source reconciliation

This implementing-team review reread cached **Include a file** revision 412843
and **Queue/Definition** revision 412985, their Ada examples, and the retained
three-file samples. The task requirements remain as described above: source
inclusion for the first, and FIFO push/pop/empty with a handled empty-pop error
for the second. No required interface, range or output was removed.

All nine source hashes for the two drivers and counter match the November 22
[retained results](../docs/evidence/bounded-library-packages-416-20261122/initial-samples/results.json).
Direct source counts are 20 lines across Include's three units and 85 across
Queue's. Independent arithmetic gives Twice(4) = 8; a list interpretation gives
the FIFO sequence and seven exact output lines above, including the full push
and empty pop leaving state unchanged. This source/output review does not claim
execution on the final compiler or universal assurance.

The November 28 delivery-preparation selected spawn setting was GPT-6.1 Sol / High,
confirmed by the integration lead; actual runtime model and effort are not
independently confirmed. No live model/effort setting or cost measurement is
inferred from the repository role policy. This review is separate from the historical lead
attribution above and is not an independent critical proof review.

The isolated native Linux x86_64 preparation render passed in managed run
`20261128T234651-2162e4da5a14`, using one requested/effective worker with CPU 7
affinity. The rendered preparation has 93 Stage 1 mappings (previously 91):
Include a file is rank 41 and Queue/Definition rank 93, both Stage 1. The complete
progression remains 1,576 candidates in 44 stages, with two unlikely, 203 excluded
and one design-pending assessment. Only the two selected task records changed;
all other generated differences are consequences of progression ordering. These
are prepared positions, not a final support-publication claim.

The existing 12 `test_rosetta.py` tests passed in managed native Linux x86_64 run
`20261128T234755-1415ea445aef` in 4.650 seconds, using one requested/effective
worker and CPU 7 affinity in the isolated preparation worktree. This includes
the current-manifest/current-coverage render comparison under hash seeds 1 and 2
and cache-failure preservation checks. `git diff --check` also passed. These are
Rosetta tooling checks; no compiler build, application execution, native proof,
Lean proof or full regression suite was run by this preparation.
