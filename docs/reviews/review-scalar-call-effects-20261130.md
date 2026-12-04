# Scalar call-effects design review and response — 2026-11-30

The owner-authorized Claude Fable 5.2 Max review examined three uncompiled
drafts against `67a4db6f18`: the typed callable catalogue, actual-input reader
and scalar read-effect transformation. The
[original report](../evidence/scalar-expression-calls-444-20261130/external-call-effects-review/run/report.md)
and retained input/execution packet identify that scope. The selected and
applied model was `claude-fable-5-2` at Max; the review finished in 1,363.727
seconds. It ran read-only through Claude CLI without Worca and performed no
compiler, prover or test execution. This is design evidence, not validation
of the finished implementation.

The reviewer found the proposed state-read set plus watched declaration identity
sufficient, with no defect in the code shown. It identified missing joins in
the proposed integration, including two that must be completed before enabling
calls. Inspection of the drafts and current readers confirms those gaps. They
belong to the already authorized transitive-read and writable-alias scope of
[#462](https://github.com/berkeleynerd/silver/issues/462); this response neither
claims a current-main admission defect nor postpones the joins beyond delivery.

| Item | Disposition and required completion |
| --- | --- |
| A1 — Boolean reads | Accepted. Add effects to the complete condition result and its native functional models/equality helpers. Resolve Boolean object reads by declaration identity; combine effects through negation, relations, grouping and both Boolean operands, including dead arms and empty loops. Reset failed results to the canonical empty effect. Require full helper contracts and discriminating package-state alias controls. |
| A2 — Writable target distinctness | Accepted. Compare every pair of writable actuals by kind and defining declaration, independently of read effects. Preserve this check in both local and package statement walkers for positional, named and mixed associations. A target's permitted own `in out` read must not hide a duplicate writable sibling. |
| A3 — Complete private-state lookup | Accepted as a required identity proof. Use an exact defining-span/kind scan with first declaration-order precedence and an explicit absent watch. Prove both hit and absence behavior on the full represented metadata domain; then connect source-derived frame rows to the existing `stateIndex`. This avoids making lookup completeness depend on an unstated spelling-uniqueness premise. |
| A4 — Watch/frame coherence | Accepted as a required proof. Changing the watch may change only its match bit, not parsing, inferred values, flows, state-read set or success. Show that a watched private state agrees with its state-read bit. Derive the caller's catalogue/frame agreement from original-source construction and preserve it through hiding and compacted frames. |
| A5 — Other expression consumers | Accepted in the existing #462 scope. Carry effects through Boolean-array subscripts, Character indexing, String slices/comparisons and Integer Image. Shape-only attributes and bare named-array inputs retain their established effect meaning. Preserve inherited array-read restrictions through every nested actual and union all statement, bound, return and output-prefix effects. |
| A6 — Simplifications and policy | Adopt the exact identity scan, canonical failure-side effect equations and the `in out` target's own incoming read. Retain the existing language rules for writable targets, sibling reads and callee `May_Write` versus actual reads. No alias-policy relaxation is selected. |

Every sibling actual starts from the same incoming flow. Short-circuit checks
may refine an operand within that actual, but Boolean call outcomes establish
no facts for another actual or the caller. Formal selector labels are not
object reads. The source-derived callee summary contributes transitive reads,
including reads absent from the written actual text. Scope roles, complete
formal masks and earlier-completion ordering remain part of the reader's
contract; a generic purity flag is insufficient.

The review explicitly did not confirm its interpretation of SPARK RM 6.4.2
with the pinned producer. We do not adopt that interpretation as producer
evidence or as a reason to change membership. The existing Silver alias rules
remain authoritative. Their stricter cases need specification/admission
controls; any additional claim about the producer must use the pinned sources
or a separately labelled discovery run.

The implementation sequence remains: establish the call-free effect carriers,
complete the typed reader and all consumer/statement joins, check every changed
complete helper contract and caller, and close the Lean reading and execution
over the same original source. The shared #465 checkpoint still requires
complete native and Lean/source assurance, applicable regressions, samples and
independent implementation review. Passing a draft helper or this design review
does not complete #462 or #444.
