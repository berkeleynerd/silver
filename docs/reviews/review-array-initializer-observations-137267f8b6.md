# Array initializer observation repair review — 2026-12-04

The native implementation owner (`445_native_design`) performed a read-only
review of the lead's array proof changes at `137267f8b6` and worker changes
`f25b16d93c`, followed by the source-candidate correction `cc9ec1d0a0`.
This is a peer review of the array proof design, not an independent review of
the reviewer's own native implementation or the complete delivery.
Selected model/effort: Astra Max. Runtime settings and token/cost telemetry
were not independently exposed. The reviewer reported approximately five
minutes of inspection and ran no new solver, Lean or runtime check.

Native comparison input: `src/silver_output_profile.adb`, SHA-256
`1d937ec24517f79819e9b51f429d9d1edb07caeb8abc04bcb7ade658fcd52e8d`.
The worker scratch snapshot was compared byte-for-byte with `f25b16d93c`.

## Assessment

The reviewer accepts the inspected array design for [#493](https://github.com/berkeleynerd/silver/issues/493),
subject to the validation and integration limits below:

- Each successful component changes only the validity operation bit, to the
  disjunction of its previous value and the current component observation.
  `Pool.writes`, `physical` and `installBinding` combine the written components'
  observations with the original operation set. Query followed by an ordinary
  component, the reverse order, no queries and an already-set incoming bit are
  all represented without requiring an initially empty operation set.
- Integer components retain the accepted complete operand and its bounds.
  Boolean components take `(After, Reads)` from the same model/command result
  and store the native `(0, 0)` placeholder. Parsed terms and nested actuals
  determine the validity bit. Both workers keep `Source_State` fixed while
  accumulating their changes in `Result_State`.
- An invalid cursor, rejected component, missing nonfinal comma or invalid final
  punctuation returns `Invalid_State`, discarding the partial store and
  accumulated observations.
- The worker token changes match the native invariant, ghost and executable
  `Put_Array_Value` calls, and full Boolean initializer result. The reviewer
  identified stale candidate fields for the helper header and removed `_After`
  selector; `cc9ec1d0a0` corrects them consistently with the reviewed model.

## Acceptance limits

This inspection does not establish a fresh kernel result or a complete source
checkpoint. The generic array theorems still need reached-reader correspondence
for all accepted and failing starts. Primitive and physical declaration
integration, focused checking of the combined array modules, actual source
gates and the public endpoints remain required. #493 remains open. The complete
independent delivery review and #480 checks are separate obligations.
