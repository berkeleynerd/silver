# Generic binding observation repair review — 2026-12-04

The native implementation owner (`445_native_design`) reviewed the proof repair
for [#492](https://github.com/berkeleynerd/silver/issues/492) at
`0667a06a767ad5459e4178b07368889ca0c04423`, including its preceding commits
`18be78983b`, `0e69557e8e`, `a0e602b7c0` and `99df64275c`. This was a read-only
peer review of the generic binding and text declaration argument, not final
independent acceptance of the complete feature or the reviewer's native code.
Selected model/effort: Astra Max. Runtime settings and token/cost telemetry
were not independently exposed. The reviewer reported approximately four
minutes of inspection, pinned to CPUs 0–1, with no new Lean, solver or
application runs.

Comparison source: `src/silver_output_profile.adb`, SHA-256
`1d937ec24517f79819e9b51f429d9d1edb07caeb8abc04bcb7ade658fcd52e8d`.
The reviewer independently tokenized the complete 110-token `Add_Binding`
expression and compared its fields and operand roles with the typed renderer.
Its space-joined token SHA-256 was
`99fc99909ab012581be0bf12b70d4294b2998847c22c26453524bcd3f8fb0493`.

## Assessment

Accept the inspected generic helper and original text declaration design.
No new material finding was identified within this scope:

- The native helper combines the incoming validity bit with
  `Value.Reads.Queries_Validity` and preserves every other incoming operation
  bit. `ComposeBindingValue`, the typed renderer/evaluator and
  `ComposeContracts` carry the full operand. Both default and explicit
  Character contracts quantify over arbitrary binding values, with
  geometry-only preconditions. Pointwise theorems and query-false/query-true
  controls include an already-set incoming validity bit.
- The only typed `explicitNoReads` construction represents the original
  `Argument_At` aggregate. Scope, legality and well-formedness checks require
  the explicit `No_Reads` syntax; a variable or projection cannot be substituted.
- The retained geometry readers project only the successful result's
  `directUses` using its original incoming operation set. Their equations
  quantify over every read effect and preserve the exact invalid state.
  This is a projection of the full result, not a query-false assumption.
- Character and String declarations evaluate their own complete reader
  operand once and forward that operand's reads into the binding update.
  Recovery lemmas select those same reads. `TextObjectRead.nextState_native`
  compares the complete parser state, and the source reading equivalence
  proves both acceptance and rejection directions.
- Original text reads and each written call's nested actuals contribute to
  the observation. An `Input_Is_Valid` query nested inside an Integer Image
  argument contributes validity while retaining incoming output operations.

The reviewer inspected retained Linux focused run
`20261204T171145-e5e291220714`: 429 imported modules and 43,816 declarations
in the fresh axiom audit, using only `propext`, `Classical.choice` and
`Quot.sound`. All 30 changed file hashes matched the captured inputs.
This was incremental evidence, not a clean build or replay of every object.

## Remaining acceptance boundary

That run did not select `ComposeBindingSource` or
`ScalarInitializerTextBindingSource`. The frozen physical `ArgumentSource`
adapter still used `toValueResult`; the package proof owner had already prepared
its correction separately. The complete physical text adapters, actual-token
source gates, selected single/packed endpoints, coordinated #493 repairs and
final independent delivery review remain required. This review does not close
#492 or establish complete #480 assurance.
