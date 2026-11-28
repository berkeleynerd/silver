# Independent Hidden_Word diagnosis and repair review — 2026-11-28

Reviewer: `/root/416_semantic_integration_continue/review_declaration_context`.
Selected GPT-6 Astra / Max; effective runtime settings, agent elapsed time,
tokens and cost were not exposed. Read-only review, with no proof jobs or edits.

The reviewer independently confirmed that native `Hidden_Word` guards scalar,
Boolean and subtype matches with `Qualifier_First = 0`, while both the old
`Compose.hiddenWord` model and typed evaluator/renderer omitted those guards.
The full native domain admits qualified entries, so this can change
`hiddenOuter` and fresh declaration frames. A qualified Boolean name spelled
`p.integer`, for example, could incorrectly hide the predefined Integer name
in the old model.

Read-only token comparison found all 101,032 implementation tokens identical to
the reviewed source pin. `Hidden_Word` is unique; its header and aspects are
unchanged. The candidate renderer matches its 378-token body. Removing exactly
three 14-token qualifier guards recovers the old 336-token renderer.

No review blocker in the three-file candidate:

- The model includes the same guards; the typed evaluator filters precisely
  the scalar, Boolean and subtype tables; the renderer emits the Ada guards.
- `List.any_filter` proves the guarded predicate for arbitrary Boolean callees,
  preserving selected-name order and excluding qualified entries from
  `Name_Is`. Filtering can inspect later qualifier fields earlier, but those
  reads are pure and total. This is value and call-domain correspondence, not
  a claim of identical evaluation traces.
- `List.mem_filter` recovers the original span-validity premises. No reachability
  assumption or restriction to unqualified states was added. `hiddenWord_meaning`
  and `hiddenOuter_meaning` retain their full native domains.

The reviewed patch SHA-256 is
`805a973efe8e8898e3486eb0bf891ea3bbe4398d88c23e30c9f1487ab0f0621d`.
All six base/candidate hashes matched the scratch manifest, whose SHA-256 is
`ac34633cab3e81c043ee5e3eb16c18ec714fa2542ae770aeb648ed23a38fa227`.

The recommended semantic target `ProcedureDeclarationModelSource` transitively
covers both declaration libraries, both source bridges, their model witnesses
and all visibility proofs, without importing FunctionSourceParts leaves.
Check the exact `VisibilityHiddenWord` source fact separately, and retain the
complete authoritative source/provenance audit requirement. Static review does
not establish Lean validation.
