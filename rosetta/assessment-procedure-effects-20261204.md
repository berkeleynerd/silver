# Procedure effects: sample assessment

**Focused application validation recorded, 2026-12-04. Complete feature
assurance and final independent review are pending.** This assesses the task/source meaning of the samples in
[#445](https://github.com/berkeleynerd/silver/issues/445), not universal language
assurance or a new supported count. [Stage #483](https://github.com/berkeleynerd/silver/issues/483)
tracks the precise `procedure-runtime-effects` mapping and final rendering.
The [capability record](../docs/procedure-runtime-effects.md) retains the
implementation, proof and delivery requirements.

The delivery lead compared the captured primary tasks, source changes and
independent expected-output calculations in
`tests/test_procedure_runtime_effects.py`. The selected lead policy is Astra
Extra High for coordination/consequential judgment; runtime-confirmed model,
effort and token/cost telemetry are unavailable for this preparation. This is
an implementing-lead assessment, not independent review or execution evidence.

## Logical operations — candidate new mapping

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
array, String signature or Boolean Image. Its proposed precise surface is
`scalar-boolean-objects`, `put` and `procedure-runtime-effects`. Only this sample
is a candidate increase to the current mapping count. The focused original-source application proof/build/execution passed in
`20261204T091038-26a2e1e85428`, including an independent expected-output
comparison. Final metadata/support changes remain pending complete assurance.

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
They do not validate these new procedure bodies. Keep their original review
metadata as prior history when installing the new assessment.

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
Retain the complete previous review object when updating the coverage metadata.

## Delivery follow-through

On the final inputs, retain the application proof/build/execution results,
source identities, original runtime/report audit results and exact outputs.
The dedicated sample test covers all three programs; the sample manifest must
also remain consistent. Add the precise supported identifier only once the
complete feature checkpoint and independent review succeed. Then update the
assessor's current-language text, the three task assessments and their previous
review metadata, render the generated pages and reconcile stage issue fields.
Broad procedures remain unsupported. Record the actual mapping gain and final
validation references here before marking the preparation delivered.

## Focused application evidence

Run `20261204T091038-26a2e1e85428` passed all five procedure-effects native methods,
including the three samples on their original author sources. Captured stdout
replays contain 689 bytes for Multiplication tables, 699 for Tau and 216 for
Logical operations, with status zero and empty stderr. Original-source hashes,
executables, raw reports, producer models and test identities are retained in
[the focused evidence packet](../docs/evidence/procedure-runtime-effects-445-20261204/README.md#first-combined-compiler-and-original-applications--2026-12-04).
It identifies compiler sources `dcb90d3c24` and the exact tested snapshot.
Subsequent driver/proof changes still need final evidence reconciliation.
This establishes the focused samples' observed behavior and application audit;
it does not finish universal source assurance, the final regression inventory,
independent delivery review or Rosetta support/render updates.
