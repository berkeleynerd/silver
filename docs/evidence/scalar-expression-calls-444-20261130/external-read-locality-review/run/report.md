# Review: read-effect and package-function locality chain (#444 / draft PR #466)

## Verdict

**No false theorem, circular premise or wrong identity found in the reviewed helper chain.** The collector, frame identity, footprint coverage, operand and nested-call locality, coherence and prefix APIs are sound as stated for their declared domains.

They are not yet connected to actual package expression functions or the writable-alias check. Two things should change now because they are cheap today and expensive later (F1, F2); the rest are honestly open joins, listed separately.

**Target:** `e8f58dd39677c4aa338d2c8bab342bca1e7608f5`, read-only, Read/Glob/Grep only. I read AGENTS.md, oracle.md, the language.md sections on functions, procedures, packages and named associations, both design docs, all listed Lean files, and the native declarations and bodies named below. Nothing was built, proved or run; "passes" below is your stated evidence, not mine.

## Findings

### F1 — Medium: `PackageFunction.LocalOn` is weaker than the locality block-bodied routines consume

- **Where:** `ScalarExpressionFunctionBody.lean:154-156` (definition), `:185`, `:219-246`; `ScalarCallReadEffectCalls.lean:105-141`. Compare `PackageLowering.lean:121-125` and `PackageDefinitions.lean:100-125`.
- **Reasoning:** `LocalOn` is conditional on `schema.Fits first`, `schema.Fits second` and `ArgumentsFit`. `SharedEnvironment.LocalOn.functions` is unconditional, and `RoutineDefinition.execute_local` requires it of every earlier callee. The only adapter is library → prefix (`ofLibrary`).
- **Example:** routine 1 is `function E (X : in T) return T is (X + S);`, routine 2 is a block-bodied function or procedure with `V := E (X);`. That is admitted (language.md 916-918, 935-944). Routine 2 executes through `SharedEnvironment` and `summaryBody` (`ScalarCallSelectedBodies.lean:61-67`), so E must sit in that environment with unconditional locality. `Prefix.Valid` cannot supply it.
- **Impact:** none on current claims. For delivery, this composition cannot close without re-threading the chain.
- **Repair:** delete the three premises. Every existing proof already discards them (`:185` is `intro left right _ _ inputs _ same`; `bodies_agree` only passes them through). The expression-body case does not need them either: seeds are constants, and `complete_agrees` uses `Fits` only to feed `packageLocalOn`. A reverse adapter (`run` → `functions` via `getD`) is then about ten lines.
- **Caveat:** I could not determine which route you intend for block bodies. If they will be rebuilt over `Prefix.bodies`, record that and the current form suffices.

### F2 — Low, but indispensable: coherence speaks about a different read than the native check consults

- **Where:** `ScalarCallReadEffectCoherence.lean:12-13, 149-158`; `ScalarReadEffects.lean:93-97`; native `silver_output_profile.adb:7624-7629, 7654-7655, 7724-7730`.
- **Reasoning:** `complete_coherent` equates the watched bit with the mask bit of the same watched read. The native private-state branch tests `not Sibling.Reads (Writable.State)`, where `Sibling.Reads` came from the `Ordinary_Input` (unwatched) read. Bridging needs `stateReads` to be watch-independent at `complete` level. Only the leaf lemma `objectRead_watch_independent` exists; it is not lifted through `bindingRead`, `calleeRead` or `complete`.
- **Impact:** "coherence passes" is true but does not yet reach the code path it justifies.
- **Repair:** one structural lemma mirroring the coherence file, giving `(complete {ctx with watch := w} t e).stateReads = (complete ctx t e).stateReads`. Then state the corollary actually used: the watched bit under `some w` equals the unwatched mask at `privateStateOf lib (some w)`.

### F3 — Low: `PackageHeader.function` ignores seed reads

- **Where:** `ScalarExpressionFunctionPackage.lean:133-141`.
- **Reasoning:** `reads` covers only the body, and `specification` is an arbitrary `List LocalInitializer`. Locality is false for a seed with a global layout that reads a private cell.
- **Impact:** no theorem is wrong, because no `LocalOn` theorem for `function` exists yet. The eventual one must restrict seeds.
- **Repair:** fix seeds to `(specificationSeeds rows).map ConstantSeed.initializer`. Those are snapshots and literals at `constantLayout` (`ApplicationPackageConstantSeeds.lean:30-36`), so `initializeLocals_agreement` applies with an empty read set.

## Answers to the hard questions

1. **Frame identity: sound.** `stateIndex_private` uses `privateStateOf_unique` for both hit and absence, with first-match on both sides and no uniqueness assumption. Identity is defining span plus kind; current slots only select a row and are never used as private IDs. Qualified rows give `none` and `noReads`. One small join remains: native passes the reference's qualifier (`adb:1355-1357, 5195-5197`), Lean uses the row's. They agree on a hit by both lookup models (`silver_scalar_expressions.adb:18-26`, `adb:605-612`).
2. **Collector: complete and flat.** It covers scalar and Boolean names, Image, Character index, slice, replace, all three comparisons, Boolean-array subscripts, callee `May_Read` and every written actual. Omitting array and text storage is justified: state and writable actuals are scalar only, and locality excludes arrays by shape and holds text in `base`. Exact equality with the native mask needs the constructive table (`materialize`); `PayloadFacts` gives uniqueness and root coverage only, not closure.
3. **Induction: acyclic.** The body closes over `prior`, and `appendRoutine_valid` needs the new function's locality from `prior.Valid`. The evaluator is the original `evaluateAt (expressionActualOps caller)` used by `CheckedInteger`/`CheckedBoolean.evaluate`. Argument order, `none` results, both short-circuit operands and same-`SharedState` frames all compose.
4. **Adapter and append/empty cases: correct.** Procedure slots (`none`) are vacuous. The expression body can satisfy locality over its admitted domain, given F3 and the open checks below. No such proof exists at this target.
5. **Shape join: valid and sufficient, and it cannot come from `PayloadFacts`.** `ExpressionActual.Readable (.integer _)` is `True`, so `Readable` does not exclude `.indexed`. It needs a grammar-level invariant by the same depth induction as `depth_original`, from an empty `ctx.arrayTable`, callee formals with `typeId = 0` (`adb:1109-1113`), and leaf-condition shape. It must cover every nested entry, not just the root.
6. **Watch independence: honest open join, not a false design.** The Lean grammars take no watch, so parsing, values and flows are independent by construction. What remains is F2 plus the certificate requirement in the next section.

## Indispensable open integration checks (confirmed)

- **Reader certificate for every watch.** The relocated `Output_Profile` certificate must relate native `(After, Reads)` to `(parse, complete ⟨names, catalog, w⟩)` for all `w`, not only `Ordinary_Input`. `Valid_Read_Effect` (`adb:1125-1135`) says nothing about `Watched_Object` for a non-state watch, so the local-target branch (`adb:7657-7662`) rests entirely on this. It also discharges `Value.After = Sibling.After`.
- **`OutputReadEffects.Checked` has no instance** at this target (`ScalarOutputCallEffects.lean:148-152`).
- **Prefix–metadata alignment for routines.** `Prefix.Matches` covers locals only, and `readPackage` takes `prior` free. Three facts are needed, preserved across `finish`:
  - `prior.routines.length = info.completed`; otherwise Lean and `Valid_Function_Head` (`adb:1030-1037`) disagree on self and forward calls.
  - Per-slot kind, `firstFormal` and signature agreement.
  - `f.reads ⊆ info.effectCells (routineAt (i+1)).mayRead`, which is exactly the `earlier` premise at `ScalarCallReadEffectFootprints.lean:134`.
- **One routine-index space** shared by `Prefix.routines`, summary-library entries and native routine ids, with expression functions present in all three.
- **Concrete grammars.** `Readers.Original` is still a hypothesis on an abstract `grammars` family in `readPackage_*`. `packageFunction_sound` still assumes `names`, `entry`, `load`, `domains` and `schemaValid`.
- **Exact native mask equality.** `Value.Reads.State_Reads` (`adb:10629`) must equal `(bodyReads body).stateReads`, including canonical masks, which needs `Routine.Typed` for `mayRead`.

## Not validated

- Lean type-checking and axiom status, and GNATprove status of any native contract.
- The grammar combinators (`objects`, `elements`, `primaries`, `InheritedAt`), the Lean `routineFrame`, and the summary-library path.
- A line-level audit of the native text and condition readers. I confirmed watch threading through the integer chain, `Boolean_Component`, `Read_Boolean_Leaf`, `Read_Function_Input`, `Read_Input_Step` and `Read_User_Call`; for the rest only by grep.
- That pooled coordinates keep spans disjoint across units. I inferred it from `unitLayout` and comments.

`complete_agrees`, `complete_covered`, `complete_coherent`, `appendRoutine_valid` and `ofLibrary_valid` have no callers at this target. They are proved helper scope, not feature completion or source correspondence.
