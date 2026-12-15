# PR #513 review of physical private component declarations

**Disposition for #417, #509 and #510.** The repair addresses the earlier
source-correspondence blocker by static inspection. I found no remaining
design correction in this scope. Closure still depends on Lean checking this
revision and the required validation. This is a pre-build review only.

I compared `3139e1ecd8a8879997d3466434497674b852d861` in
`tmp/pr513-components-417` with `31bab5cd69074d4f72074aa578521672fd31b290`,
the target of `endpoint-correspondence-513.md`. This review applies
`oracle.md` lines 7–14 and 26–29, `docs/protected-objects.md` lines 284–300
and `docs/trusted-boundary.md` lines 1658–1695. Lean references are relative
to `proof/Silver/`.

## What changed at the native call

- The private loop in `src/silver_output_profile.adb` lines 10615–10629
  calls the object reader after the capacity guard and before the progress,
  constant and literal tests. `ProtectedDeclarationNative.lean` lines
  124–136 supply the named true argument. `ProtectedDeclarationPhysical.lean`
  lines 16–22 replace exactly the object slot. The worker at
  `ProtectedPhysicalComponents.lean` lines 17–21 calls `PackageObjectNative.run`
  with the actual selector, local flag false, `noFunctions`, the selected
  library and the original storage. These are the defaults and branches at
  Ada lines 10187–10190, 10217–10246 and 10273–10280.
- `ProtectedComponentObjectExecution.lean` lines 15–57 preserve the caller's
  base callbacks. `ProtectedComponentPhysicalReader.lean` lines 20–73 compare
  the entire result, including empty reads, on every supplied frame in the
  domain and every metadata value. No successful name, literal, type, value
  or terminating semicolon is assumed. The constraint comes from
  `ScalarWorkerPackageCompletionReader.lean` lines 23–35. The scalar and
  condition workers come from `ScalarWorkerPackageGlobalReader.lean` lines
  18–26 and `ScalarWorkerPackageGlobalValues.lean` lines 12–24.
- `ScalarWorkerPackageGlobalObjects.lean` lines 53–102 and 122–161 use the
  common suffix and actual initializer position. The Integer comparison at
  `ScalarWorkerPackageGlobalOperands.lean` lines 13–22 establishes the
  declaring-name mask, elaboration and absence of reads. The Boolean
  comparison at `ScalarWorkerPackageGlobalCondition.lean` lines 197–248
  covers the condition cursor as observed through the independent static
  reader and semicolon check. When the static cursor is zero, both object
  reads reject for every condition cursor. Equality of unused Boolean
  result fields is unnecessary for this caller.

## Why the comparison covers successive and rejected attempts

- `ProtectedComponentScope.lean` lines 25–79 derive preservation and both
  lookup misses from the actual tables after `Hide_Outer`. Lines 81–163
  establish the next frame and scope from a successful append, including
  prior private cells and the singleton Integer value. The physical reader
  handles a dead hidden frame before invoking this reasoning. It uses the
  hidden frame's backing and bounded cursor at lines 48–73.
- `ProtectedDeclarationPhysical.lean` lines 26–96 and 180–192 preserve
  source, frame and scope through entry, member hiding, the private boundary
  and successful component steps. Lines 155–178 compare the full native step
  at its input, including the last failed attempt. Lines 98–153 and 194–242
  transfer the same local stores through both loops in both directions.
  A return needs no subsequent reader frame. It still retains the exact
  returned store, including earlier metadata writes. The final equivalence
  compares every requested result against `read`.
- `ProtectedPhysicalComponents.lean` lines 26–61 supply the package entry
  and continuation invariant, component equality and physical procedure
  equivalence to the very `protectedSpec` slot used in the enclosing package
  tree. The ordinary outer proof uses the same domain and steps in
  `ScalarWorkerPackageSpecification.lean` lines 36–55 and
  `ProtectedPhysicalSpecification.lean` lines 273–322. The true branch uses
  that slot in `ProtectedPackageIteration.lean` lines 16–25 and 79–80.
  In `ProtectedCurrentSourceSafety.lean` lines 19–63 the new evidence is
  constructed inside `PackedDeclaration` for a valid bundle layout before
  any specification, body or Main acceptance requirement. Lines 73–116
  return it through `packed_safety` for the same library, source and storage.

## Ordinary path and outstanding evidence

The shared `DeclarationMask` captures a valid span and two lookup misses.
Ordinary globals still use `newNameAllowed`. Lines 143–153 of
`ScalarWorkerPackageGlobalNames.lean` derive the mask from that check, and
`ScalarWorkerPackageGlobalCondition.lean` lines 250–254 retain the original
`ConditionAgreement`. The classifier and nested scalar flow consume the
derived facts in `ScalarWorkerPackageGlobalTables.lean` lines 113–176,
`ScalarWorkerPackageGlobalScope.lean` lines 28–34,
`ScalarWorkerPackageGlobalRelations.lean` lines 91–99 and 187–191 and
`ScalarWorkerPackageGlobalScalarFlow.lean` lines 114–142. I found no added
external agreement premise, narrowed public input, change to the Ada
reader or relaxation of the ordinary checks.

The added cases in `tests/test_protected_object_readers.py` lines 110–123
exercise shadowing of two exports, a bounded Integer, rejected references
to previous private cells and a missing final semicolon. I read the cases
without executing them. Confirm the changed shared helpers, both declaration
loops and public endpoint in Lean and the reader controls on the delivering
inputs. Any later changes to this argument require comparison to this SHA.

## Scope and timing

Static inspection on Linux ran from 05:07:42 through 05:09:57 UTC on
2026-12-13 (2 minutes 15 seconds). Both status checks showed the same clean
review target. The diff had 13 Lean files and one Python test file.
The selected assignment was GPT-6.3 Astra Max. The live backend, effort,
token count, cost and separate CPU telemetry were unavailable. Shell
inspection used affinity 0–7 and a 65,536 KiB stack limit. No worker
reservation, build, proof, test, external request, tracked edit or publication
was made. This review grants no integration or delivery approval.
