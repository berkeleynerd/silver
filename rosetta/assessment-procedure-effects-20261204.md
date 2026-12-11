# Procedure effects: sample assessment

**Validated for reviewable delivery, 2026-12-11.** The three original samples,
tutorial, complete Linux native and Lean/actual-source assurance, and exact render
have independent delivery acceptance at candidate `582016eece`. The
[final review](../docs/evidence/procedure-runtime-effects-445-20261204/delivery/final-delivery-review.md)
and [capability delivery account](../docs/procedure-runtime-effects.md#delivery-assurance-and-validation)
record exact inputs and applicability. Feature merge remains the owner's separate
decision. The stage issue tracks the precise `procedure-runtime-effects` mapping. [Feature #445](https://github.com/berkeleynerd/silver/issues/445) · [Stage #483](https://github.com/berkeleynerd/silver/issues/483) · [Capability record](../docs/procedure-runtime-effects.md)

The delivery lead compared the captured primary tasks, source changes and
independent expected-output calculations in
`tests/test_procedure_runtime_effects.py`. The selected lead policy for that
assessment was Astra Extra High for coordination and consequential judgment.
Runtime-confirmed model, effort and cost telemetry were unavailable for that
review. The evidence below identifies the separate execution runs.

## Logical operations — one new validated mapping

The [captured task](l/logical-operations/task.wiki), revision 412885, asks for a
routine taking two Boolean values and printing their and/or results and not of
the first argument, plus additional supported operations such as xor.
[The sample](../samples/rosetta_logical_operations.adb) has a two-Boolean-input
`Logical_Operations` procedure and a reusable `Show_Boolean` printing helper.
It prints the required four results with explicit labels and exercises all four
Boolean input pairs. The task asks for output rather than a returned Boolean;
Ada's procedure form preserves that interface. The helper is not a substitute
for the distinct printing-function requirement of Short-circuit evaluation.

The expected byte sequence is calculated independently using Python's Boolean
operations and inequality for xor. The source uses no stored validity relation,
array, String signature or Boolean Image. Its precise surface is
`scalar-boolean-objects`, `put` and `procedure-runtime-effects`. Only this sample
adds a mapping. The two focused original-source application runs below verified
the four labelled lines against the independent truth table.

## Multiplication tables — existing mapping

The [captured task](m/multiplication-tables/task.wiki), revision 414747, requires
a formatted 12-by-12 upper-triangle table.
[The source](../samples/rosetta_multiplication_tables.adb) extracts field padding
into `Show(Value : in Cell_Value)` and line endings into bare `End_Row`.
`Cell_Value` spans 1 through 144. A one-digit number receives two padding spaces
plus its two-byte Image; a two-digit number receives one plus three; a three-digit
number receives its four-byte Image. Every field is therefore four characters.
The header, row labels, diagonal, lower-triangle spaces and all upper products
are preserved: thirteen lines, each fifty-two bytes before LF. The expected
output uses independent Python numeric field formatting, not the Ada helper's
branch structure. This refactor adds no Rosetta mapping.

The prior assessment and November 7 validation retain their original input
scope in [the sample expansion assessment](assessment-sample-expansion-20261107.md).
The revised coverage record preserves that review under `previous`. The
December runs below exercise the extracted procedures.

## Tau function — existing mapping

The [captured task](t/tau-function/task.wiki), revision 413079, requires the
positive-divisor count for every input 1 through 100.
[The source](../samples/rosetta_tau_function.adb) retains the bounded `Tau`
function and extracts its labelled output into `Show(N : in Positive_Input)`.
It still checks every possible input in that subtype and emits all one hundred
results. The existing increment guard cannot truncate a count: before candidate
d, at most d-1 of the previous candidates contributed, so the pre-increment
count is at most 99. The output test separately enumerates positive divisors in
Python. This refactor adds no mapping and imposes no unrequested column layout.

The original October assessment, November function review and December
scalar-expression reviews remain history in
[the scalar-expression assessment](assessment-scalar-expressions-20261130.md).
The revised coverage record retains the complete nested review history.

## Delivery follow-through

The reviewed coverage adds `procedure-runtime-effects` and revises the
assessor's language description and the three source records. Broad procedures
remain outside this delivery. Short-circuit evaluation requires printing
Boolean functions, and Two sum requires a returned index array.

These metadata edits were prepared in a harness turn recorded as
`gpt-6.2-astra` at `max` effort. The original assessor, assessment date, rubric,
model, effort and captured revision remain on each task. The review object
distinguishes this reconciliation from the earlier task/source review.

The accepted final checkpoint covers the exact generated Rosetta bytes and
retains matching original-source proof, build, report and execution evidence.
The independent reviewer matched all 1,784 rendered hashes to the candidate and
checked the twelve-method renderer fixture terminal. The seven application
methods passed in `20261205T002040-21835df03729`; their sources and outputs match
the candidate. The final 919-method inventory combines 855 applicable original
passes, those seven passes and 57 exact-candidate control passes. [Final controls](../docs/evidence/procedure-runtime-effects-445-20261204/regression/controls-582016eece.json)

## Focused application evidence

Run `20261204T091038-26a2e1e85428` passed all five procedure-effects native methods,
including the three samples on their original author sources. Captured stdout
replays contain 689 bytes for Multiplication tables, 699 for Tau and 216 for
Logical operations, with status zero and empty stderr. Original-source hashes,
executables, raw reports, producer models and test identities are retained in
[the focused evidence packet](../docs/evidence/procedure-runtime-effects-445-20261204/README.md#first-combined-compiler-and-original-applications--2026-12-04).
It identifies compiler sources `dcb90d3c24` and the exact tested snapshot.

Run `20261204T175338-023f6e77772f` subsequently passed seven native methods
on the compiler inputs at `38f095f583`. All three sample sources match their
earlier tested bytes. Their output replays again matched 689, 699 and 216
bytes respectively, with status zero and empty stderr. The retained archive
includes the original sources, reports, executables and outputs. That compiler
precedes the #496 auditor repair. [Application run and archive](../docs/evidence/procedure-runtime-effects-445-20261204/README.md#report-callers-catalogue-and-original-application-replay-on-december-4)

## Reviewed render and fixture results

Linux run `20261204T195241-c4196922e3a9` rendered all 1,782 cached tasks
from metadata commit `543a7db6f6`. It retained the input manifest and the
hashes of the 1,782 task pages, progression and root listing. The cached
manifest stayed byte-identical. [Original render and fixture receipts](../docs/evidence/procedure-runtime-effects-445-20261204/delivery/rosetta/receipts.json)

Stage 1 grows from 94 mappings to 95 in the accepted render. Logical operations
moves from Stage 5 to Stage 1. Multiplication tables and Tau function remain
in Stage 1. Short-circuit evaluation and Two sum remain in Stage 5. Across
the 1,576 ranked candidates and 44 stages, every other task keeps its stage
and every remaining construct keeps its stage number. Of the 62 changed
task pages, 59 change only the generated position line. Stage #483 maps to
Stage 1 at delivery.

Managed run `20261204T195303-2242a142c56b` passed all twelve
`test_rosetta.py` methods in 7.257 seconds of unittest time. These include
rendering the full assessment set under two hash seeds. The render and
fixtures each ran on one worker pinned to guest CPU 6. Their results cover
the reviewed metadata and generated pages. Complete feature assurance and
independent delivery acceptance are recorded above; the retained December 4
runs keep their original input scope.
