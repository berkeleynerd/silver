# Review: legacy scalar source bridge vs. the relocated reader (#444 / PR #466)

Read-only; nothing was built or run. **[F]** marks a fact read in this snapshot, **[H]** a design hypothesis I could not verify. The generated certificates in the snapshot are stale (`OutputBodyLines*` still contain `Scalar_Expressions.Read_Expression`), so no `decide +kernel` claim below is confirmed.

## Verdict

The legacy bridge cannot be repaired in place: its central theorem is false as stated, and its source checks describe functions that no longer exist. The fix is a split:

- **Helper-only consumers** stay as they are, behind a smaller bundle backed by the already-written `PackageSource.actual_checked`.
- **Default-frame reader consumers** stay behind one new actual-reader adapter. That adapter needs one missing full-domain proof.
- **Consumers whose Ada call now passes a non-default frame** cannot be retained by an adapter alone.

## 1. Diagnosis

**Genuinely invalid**

- **[F]** `interpreted_readExpression_table`, `interpreted_readExpression` and `model_equations.expression` (`ScalarExpressionNativeEquations.lean:141`, `:275`, `:307`).
  - `Equations.expression` (`ScalarExpressionNativeDefinitions.lean:112`) pins `readExpression` to `expressionEquation`, the old group-or-atom dispatch (`ScalarExpressionNativeDenotations.lean:145`).
  - The conclusion targets `tableReader`, now `checkedNestedStep` precedence (`ScalarExpressionNativeModel.lean:64`, `:246`).
  - The equations determine the old parenthesised reader, which differs from the new one on `1 + 2`. The statement is false, not just unproved.
- **[F]** `ReviewedShape`, `ExpressionTranslation`, `Declarations`, `Headers`, `checked_source` (`ScalarExpressionSourceChecks.lean:20`, `:26`, `:59`, `:93`, `:182`).
  - They assert bodies for `read_array_atom`, `read_atom`, `read_unary`, `binary_after`, `read_compound`, `read_group`, `read_expression`; `src/silver_scalar_expressions.adb` has none of them.
  - They also assert a 4-field result and a Boolean `Unary_Result`; the source has `Operator : Character` and a `Reads` field (`silver_scalar_expressions.adb:187`, `:199`, `:224`).
  - `ScalarExpressionSourceShape.lean` is a stale whole-file pin.
- **[F]** `Equations` fields `binaryAfter`, `arrayAtom`, `atom`, `readUnary`, `compound`, `group` (`ScalarExpressionNativeDefinitions.lean:67`, `:84`–`:111`) have no physical counterpart with those signatures.
- **[F]** Five semantic changes rule out "same statement, new proof" for the reader:
  - Two masks compared with `Packages.Same_Name` (`silver_output_profile.adb:1356`; `silver_package_bindings.ads:147`).
  - Bounds come from `Scalar_Binding_At (Names, Facts, Declaration_Count, Index)` (`silver_output_profile.adb:1362`).
  - `Element_Array` holds intervals (`silver_array_bindings.ads:27`), while the model uses `Initials := List Int`.
  - The subscript read forwards `Initials`/`Elaborating` (`silver_output_profile.adb:1288`).
  - A fifth `Reads` field.

**Stale in shape, still true as a value projection**

- **[F]** `literal`, `unary`, `binary`, `close`, `arrayAttribute`: current bodies exist as `fullLiteralBody` … `fullCloseBody` (`ScalarExpressionFullPrimitives.lean:30`–`:71`) and `fullArrayAttributeBody` (`ScalarArrayAttributeFullNative.lean:17`).

**Merely over-broad imports**

- **[F]** `interpreted_lookup`, `interpreted_lookup_qualified`, `interpreted_readReference`, skip, nameAfter, symbol. Their typed bodies are exactly what `PackageSource.Checked` pins (`ScalarExpressionPackageSource.lean:89`, `:97`, `:99`).
- Consumers: `ApplicationPackageEffectsImports.lean:22,46`, `ApplicationPackageCalleeImports.lean:35,43`, `ApplicationPackageCallComposition.lean:67`, `ApplicationPackageCallFinishImports.lean:80`, `ApplicationPackageStatementImports.lean:140` (attribute), and the lookup/reference uses in `PredicateNativeLibraries`.
- They fail only because they take the whole `InterpretedSource`.

**Not wired**

- **[F]** Nothing imports `ScalarExpressionPackageSource`, `ScalarOutputReaderSourceChecks` or `ScalarOutputConsumerSourceChecks`. `ComposeSourceBridge.lean:37` and `PredicateSourceBridge.lean:28` still demand the stale `CheckedSource`.
- **[F]** Reader bodies are evaluated only in `ScalarInitializerPackageNoCallsReader.lean`, and nothing imports that file. The existing "flat no-call mapping" has no consumer.
- **[F]** Consumer typed bodies still render a callee absent from `src`: `ComposeExpressions.lean:930,972,974`, `PredicateFlowReaders.lean:86`, `PredicateCountedBoundSource.lean:56`, `PredicateNativeExpressions.lean:104,113`, `PredicateArrayBodyNative.lean:171`, `ApplicationPackageDeclarationsObjectNative.lean:47`. `ApplicationPackageDeclarationsObjectScalarSource.lean:16-38` even pins a `read_expression` spec header.

## 2. Smallest sound replacement

**Step A: retained helpers (no new mathematics)**

Owned files: `ScalarExpressionNativeModel.lean`, `ScalarExpressionNativeDefinitions.lean`, `ScalarExpressionSourceChecks.lean`, `ScalarExpressionSourceBridge.lean`.

- Cut `Equations` down to `lookupModel`, `lookup`, `readReference`, `skip`, `nameAfter`, `symbol`, `arrayAttribute`.
- State `arrayAttribute` against `fullArrayAttributeBody`, with `readArrayAttribute` returning `FullResult`.
- Set `CheckedSource := PackageSource.Checked Source.scalarExpressionSpecTokens Source.scalarExpressionBodyTokens` and `checked_source := PackageSource.actual_checked`.
- **[H]** The existing `interpreted_lookup*` and `interpreted_readReference` proofs carry over as a signature change.
- Restate `interpreted_arrayAttribute` as `.toResult = ArrayAttributes.read …` and `.reads = noReads`.
- Delete the reader typed bodies, the reader `Equations` fields, `interpreted_atom`, `interpreted_readExpression*` and the reader half of `model_equations`.

**Step B: one actual-reader adapter**

New file, e.g. `ScalarExpressionActualReader.lean`, over `AtomSource.Frame`.

- `Helpers` is the union of the existing callback records: `ReaderCalls`, `PrimitiveCalls`, `AtomSource.Calls`, `ArrayAtom.Calls`, `SignedSource.Calls`, `GroupSource.Calls`.
- `Interpreted h` says each physical helper equals its existing typed body on its full native precondition.
- **[F]** At `No_User_Calls` that precondition places no constraint on `Facts`, `Declaration_Count` or `Exec_Context` (`silver_output_profile.adb:1176-1188`), so the equations must not assume any.

```lean
theorem interpreted_flat (h : Helpers) (source : Interpreted h) {f : AtomSource.Frame} {text}
    (valid : ValidText text) (names : ValidEnvironment text f.names)
    (mask : ValidMask text f.maskFirst f.maskAfter) (table : ArrayBindings.ValidTable text f.arrays)
    {values : ArrayBindings.Initials} (fit : ArrayBindings.ValidInitials values)
    (cells : f.initials = ArrayBindings.InitializerCells.ofList (values.map .singleton))
    (noCalls : f.catalog.role = .noUserCalls)
    (inert : f.execContext.maskFirst = 0 ∨
      (f.execContext.maskFirst = f.maskFirst ∧ f.execContext.maskAfter = f.maskAfter))
    (p : Nat) (bound : p ≤ text.length + 1) (sign : Bool) (mode : ArrayReadMode) :
    (h.readIntegerExpression f text p sign mode).toResult =
      FlowReader.read text p f.names f.facts f.declarationCount f.arrays
        f.maskFirst f.maskAfter sign values f.elaborating mode

theorem interpreted_flat_reads … (plain : f.catalog = noFunctions) (unwatched : f.watch = none) :
    (h.readIntegerExpression f text p sign mode).reads = noReads

theorem model_interpreted : Interpreted modelHelpers
```

- `cells`, `noCalls`, `inert` are call-site facts. Each consumer must discharge them from its own typed call; they are not domain restrictions on the helper.
- **[F]** The target `FlowReader.read` already exists, with `read_no_flow` giving the legacy `ArrayGrammar.read` conclusion and `read_in_flow` giving the Predicate overlay form (`ScalarFlowReader.lean:132`, `:148`, `:155`). It is currently unused.
- I recommend the uniqueness form (`∀ h, Interpreted h → …`). It keeps the consumers' existing `∃ native, Interpreted native ∧ link` shape and trust story.
- **[F]** `PackageNoCalls.integer_source` is the model-witness half for one frame only: empty table, `elaborating := true`, identifier mask, `.allElements` (`ScalarInitializerPackageNoCallsAtom.lean:19`).

**Reusable checked arguments [F]**

- All per-body `*_denotation` and `*_model` lemmas (`ScalarOutputReaderBodies.lean:47-141`, `ScalarOutputSignedSource.lean:98,121`, `ScalarOutputGroupSource.lean:131-179`).
- `expression_summary` and `group_summary` (`ScalarOutputIntegerGroups.lean:47`, `:138`).
- `ArrayAtom.singleton_projection` and `inherited_index`, which reconcile the subscript's `[] false` with forwarded initials (`ScalarOutputArrayAtom.lean:147`, `:162`).
- `BindingSource.Interpreted` and `interpreted_ranges` (`ScalarFlowBindingSource.lean:29`, `:65`), and `projected_binding` (`ScalarFlowReader.lean:43`).
- `table_read_step` and `tableReadStep_congr` (`ScalarExpressionNativeTableStep.lean:14`, `:46`).

**Missing**

1. **Table-frame atom lemma.** Generalise `atom_branches` (`ScalarInitializerPackageNoCallsAtom.lean:65`) to an arbitrary table, both elaboration values, three modes and flow bounds. Target: `tableAtomStep` at the overlay `readingNames f.names f.declarationCount (coveringFlow f.names f.facts)`.
2. **Mask lemma on the declared domain.** `mask_eq` (`ScalarInitializerPackageNoCallsAtom.lean:41`) covers only identifier masks; the Ada precondition is `Valid_Name_State`. **[H]** The general `sameName = masked` equality is probably provable. If it is not, state the adapter against `sameName` rather than shrinking the domain.
3. **The strong induction** on `text.length + 1 - p`, with mode `.noElements` carried for subscripts. **[H]** `singleton_projection` needs its names argument decoupled from `f.names` for the in-flow case.
4. **Source pins [F]:**
   - `Read_Tail` and `Read_Closed_Groups` occur only as rendered callee names (`ScalarOutputReaderSyntax.lean:158`, `ScalarOutputGroupSource.lean:84,89`). Their Static posts (`= Tail_Model`, `= Group_Tail_Model`) are not pinned in any reader `Checked` structure.
   - I found no instantiation of `BindingSource.Checked` on `Source.outputBodyTokens`.

**Adjacent, not solved here [F]:** the user-call frame supplies `NativeInput.Calls.integer` as `integerResult … reachedSource` by definition (`ScalarCallNativeInput.lean:80`). A frame-generic `Interpreted h` can serve that closure later.

## 3. Shortcuts that lose a guarantee, and validation order

**Shortcuts to avoid**

- **Re-pinning `SourceShape` or regenerating certificates only.** `ExpressionTranslation` would still assert non-existent bodies.
- **Replacing `Equations.expression` with the new step, or adding `readExpression = tableReader`.** That is a premise equal to the goal.
- **Repairing only `model_equations`.** That gives non-vacuity for a `Calls` record no Ada function inhabits.
- **Reusing `readInteger_value` for table consumers.** It narrows to empty arrays, elaborating, and identifier masks. The Ada callers at `silver_output_profile.adb:2822-2923` and `:3584-3642` are wider.
- **Instantiating Predicate at `No_Body_Context` or empty flow.** That drops the second mask and the flow selection (`silver_output_profile.adb:4631-4634`).
- **Projecting to `.toResult` where the caller forwards `Reads`** (`silver_output_profile.adb:2348`) without proving `noReads`.
- **Quantifying `initials : List Int` as if physical.** Cells are intervals; each consumer must prove the singleton hypothesis.
- **Identifying `tail` with `tailModel` by definition**, as `readerCallbacks` does (`ScalarInitializerPackageNoCallsReader.lean:33,36`).
- **Leaving consumer bodies rendering `read_expression`, or dropping modules from the `Silver.lean` root** to get green.

**Focused validation order**

1. Regenerate the spec, body and output-body certificates.
2. `ScalarExpressionPackageSource`.
3. `ScalarOutputReaderSourceChecks`, the reader part of `ScalarOutputConsumerSourceChecks`, and the new pins from item 4 above.
4. The adapter file (pure Lean), with an axiom audit of `interpreted_flat`.
5. The rebuilt `ScalarExpressionSourceBridge` and the helper-only consumers.
6. Reader consumers, smallest first: `ApplicationPackageDeclarationsValueImports`, then `ComposeArrayImportMeaning` → `ComposeSourceBridge`, then `PredicateLoopHelpers` and `PredicateFlowReaderLibraries` → `PredicateSourceBridge`.
7. The complete checkpoint.

## 4. Retain or replace

**Helper-only consumers: retain.** Only the bundle type changes.

**`ApplicationPackageDeclarationsValueImports.scalar_value` (`:51-61`): retain behind the adapter.**
- **[F]** Its Ada call is the default frame: `Read_Integer_Expression (Text, Result.Init_First, Result.Frame.Scalar_Names, First, Last, Elaborating => True)` (`silver_output_profile.adb:9950`). `table_read_empty` still closes it.
- Its source modules must render `read_integer_expression` and pin the real header (`silver_output_profile.adb:1228-1251`).
- **[F]** The comment at `ApplicationPackageDeclarationsObjectNative.lean:55`, saying no defaulted formals are omitted, is now wrong.

**Compose: partly retain.**
- **[F]** Default-frame sites are retainable with a renamed callee: `ComposeExpressions.lean:1527` and `ComposeArrayTypeNative.lean:58,60`, matching `silver_output_profile.adb:2822-2827` and `:2919-2923`.
- **[H]** `ComposeArrayExpressions.lean:56` is retainable only if `State.Array_Names.Values` is singleton-valued at that point; I did not verify this.
- **[F]** Not retainable: image (`ComposeExpressions.lean:1388`), slices (`ComposeStringNative.lean:284,303`) and scalar declaration (`ComposeExpressions.lean:1679`). Their Ada calls now pass policy, facts, context and catalogue (`silver_output_profile.adb:2024-2050`, `:2336-2340`, `:3032-3035`).
- One `.scalarRead` link (`ComposeArrayImportMeaning.lean:34-48`) can no longer stand for all of these sites. The non-default ones need their own constructors and source checks.

**Predicate: replace the leaf, conditionally keep downstream.**
- **[F]** `Read_Scalar_In_Flow` now passes base names, facts and `Exec_Context => Context`. `Read_Counted_Bound` is a direct call, not the `Gate` declaration pinned at `PredicateCountedBoundSource.lean:56` (`silver_output_profile.adb:4662`).
- The `Meaning.scalar` leaf over an overlay environment (`PredicateFlowReaders.lean:134-139`) is the wrong callback shape. Use the adapter plus `read_in_flow`, which needs `facts.count = names.length`.
- Open obligation: legacy `readScalarInFlow` has one mask (`PredicateConditionAdmission.lean:120`); the source applies two. **[H]** Either inertness follows from `Legal`/`Valid_Context`, or the Predicate target must change. I could not determine which, and it must not be assumed.

**Pure model (`tableReader`, `ArrayGrammar.read`, `table_read_step`): keep.** Label it explicitly as the specification-level target with no physical correspondence of its own.
