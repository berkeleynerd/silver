# Proof-design review: #444 source-to-execution and tool-pipeline integration at `dee88b8234`

**Verdict.** The new endpoints prove that *some* decoded program checks and runs safely for every argument list, but their statements do not yet fix *which* program. So they cannot yet carry a tool contract or replace the old authoritative-source claims. Three statement-level gaps are essential:

- the syntax witnesses sit under `∀ raw`;
- control-flow nodes are tied to the source only through the permissive `Walk`;
- the package routine library and its per-routine checks are existential.

A retained canonical scanner reading does suffice. Uniqueness over `Walk` or `Executed` is not needed and, by my reading, not true. None of this is a defect in shipped main.

Read-only review; nothing was built or run. Paths are under `proof/Silver/`.

## 1. Established versus not yet claimable

**Established (statements inspected)**

- **Single Main.** `actual_compile` (`ScalarInitializerSingleCompileSourceChecks.lean:15`) gives the literal checks of both Output_Profile files. For readers satisfying `FormEquations` (three calls) and the six `PublicContracts`, acceptance yields `CompileExecution`: a unique form, and per `raw` a completed footer, `ChosenArgument`, `AtBegin` and `Executed`.
- **`Executed`** (`ScalarInitializerMainRun.lean:12`) carries:
  - declaration checks `Discharged`, i.e. every check `InFragment` (`ScalarInitializerMainRoutineSteps.lean:56`), including every Main-local routine (`ScalarInitializerMainSequence.lean:27`);
  - the exact `code.check` result with discharged body obligations;
  - `code.run`, a `Fits` result that includes effect validity, and rejection on invalid input.
- **Packed application.** `accepted_program` (`ScalarInitializerApplicationProgram.lean:186`) gives `Nonempty (Program …)` with `UnitHistory`, `PrefixFacts` and `∀ raw, Invocation`. `accepted_execution` adds `Initialization` with row source relations, `specChecks`, `stateChecks`, and stores equal for every `raw`.
- **Per routine row**, source and checks are proved and then dropped: `expression_successor` (`ScalarExpressionFunctionPackageNativeSuccessor.lean:70`) and `physical_ordinary_library` with `Installation.Original` (`ScalarControlPackageLibrary.lean:68`).
- **Generic pieces** that mention no old context:
  - `Predicate.Check`, `InFragment`, `Refines`, `fragment_of_refines` (`PredicateChecks.lean:15-94`);
  - `Tools`, `Pipeline`, `BoundedFragment` (`ApplicationPackageOriginalToolAssurance.lean:197-313`).

**Not yet claimable**

- **One program for all arguments.** `CompileExecution` (`ScalarInitializerSingleCompile.lean:86-98`) and `Invocation` (`ScalarInitializerApplicationProgram.lean:157`) quantify `option final rows checks code` after `raw`. `sourceHeader` takes `raw` first (`ScalarInitializerMainFromHeader.lean:34`).
- **Source determines the bodies** of Main, Main-local routines and package ordinary routines (section 2).
- **Package routine meaning.** `Program.routines` and `Program.library` are constrained only by `PrefixFacts`: validity, counts, effects equal to metadata, typing, locality. Nothing ties bodies to source. `routine_prefix_fold` and `physical_expression_prefix` return only `PrefixFacts`.
- **A complete ordered inventory**, a process-level `execute`, or any `ToolContract`/`Pipeline` on the new program.
- **The old documented claims** for this language (`docs/assurance.md:73-129`). `proof/Silver.lean:4-5` imports only the old endpoints, and the new endpoint modules have no importers outside their own chain. Whether the old modules still check against the current source tokens is unverified.
- **Applicability of the old `ToolContract`.** Old `Context.Admitted` is acceptance under `packageCalls context.completion …` (`ApplicationPackageOriginalSelection.lean:28`). New acceptance is under `imports.wrapper` (`ScalarInitializerApplicationProgram.lean:132`). These are different callee records with no identity between them.

One caveat on `actual_compile`: its statement binds only scan step, suffix and form result to source. The inner callees appear as the model `calls budget`. I did not check whether other modules bind them.

## 2. The source-identity question

**Finding** (from the constructor types; I did not build a Lean counterexample). `Walk` (`ScalarCallConditionalComposition.lean:86`) is cursor-anchored at `basic` and `procedure`, because the leaf reading fixes the next scan. It is not anchored at:

- **`conditional` (lines 97-106):** `testInput`, `noInput` and `joined` relate to their neighbours only by facts or flow equalities, with no cursor link.
- **`iteration` (lines 108-118):** `Header.Operands` is `∃ start` (`ScalarCallLoopHeader.lean:70`), and `bodyInput` and `joined` are tied only by flow.

So a `Walk before code after` can contain a branch or loop read elsewhere in the file, or skip statements after a join, whenever the flows agree. The file's own docstring (lines 82-85) says the relation does not assert the token, cursor and mask correspondence.

The `∃ code` comes from `BlockReading.decoded` (`ScalarControlOrdinaryArms.lean:97`), so the canonical witness the proofs construct is erased. The reviewer is right that two `Executed` witnesses need not agree. More to the point, a single `Executed` does not identify the source's behaviour. That is a semantic-preservation gap in the statement, not a safety gap. The same applies to `PackageBody.BlockAt.source` (`ScalarControlPackageBlock.lean:56`) and to local routine bodies.

**Answer.** Yes, a retained canonical reading suffices. Do not prove uniqueness over `Walk`, and do not edit `Walk`, since every consumer would rebuild. Instead retain the native evidence the walkers already hold when they build each node:

1. Add one scan-indexed trace beside `MaskTrace` (`ScalarControlApplicationMaskTrace.lean:23`), with the same constructors but indexed by `ApplicationScan` instead of `Masks`:
   - `basic`: `StepAt before item next`.
   - `procedure`: `ProcedureCall.Original` at `before`.
   - `iteration`: `Loop.Checks s header r` and `Loop.Selected s header r`, starting at `s.before`, body from `s.enter r`, continuation from `s.afterBody r inside`.
   - `conditional`: `Control.Original` at the native tested scan, the false arm at the native alternative cursor (the `Alternatives` cases `done`/`otherwise`/`elsif`, `ScalarControlOrdinaryArms.lean:14`), continuation at the native joined scan.
   - Include the dispatcher tests (`Keyword.conditional.after`, `Keyword.loop.after`, `atBodyStop`) so node kinds are disjoint.
2. Carry it in `TracedReading.decoded` and the ordinary `BlockReading` property. Export it through `MainPhysical.BlockAt`, `RoutineCode.Source.original`, and local `LocalAt`/`ProcedureAt`. `Walk` and `MaskTrace` stay as they are.
3. Prove a determinism lemma: the same start scan gives the same `code` and end scan.

Leaf determinism for step 3 looks cheap where I checked: `Assignments.At.unique` exists (`ScalarCallMixedAssignments.lean:86`), `ArrayWrite.At` is equation-style, and the null and assignment end scans are explicit functions. I did not check `OutputStatement.At`, `TextAssignment.At`, `Rejection.At`, `ProcedureCall.Original` or the condition readings.

**Essential versus optional**

- **Essential:** the anchored trace (steps 1-2).
- **Required before two specific claims are restated:** the determinism lemma. The claims are "every original reading agrees" and joint inhabitation. Both were added for external-review finding L1: "selecting an assured reading alone did not establish agreement with every other reading" (`docs/reviews/review-f6b7e22223/README.md:108`).
- **Optional:** structural equality of whole programs in the style of old `Program.unique`. Agreement on ordered checks and the per-environment result is all the contract consumes.

## 3. Minimum repair order

1. **Anchored trace** as above. Everything later is indexed by it.
2. **Hoist syntax out of `∀ raw`.**
   - `recoverWithProgress` (`ScalarInitializerMainPhysicalScan.lean:72`) already returns an argument-free declaration `Walk`, but `AtBegin` drops it. Retain that path and the anchored body.
   - Restate as `∃ option final rows checks code, <source facts> ∧ ∀ raw, ∃ stores result, AtBegin … ∧ Executed …`.
   - `option` is fixed by `readArgument`; `stores` and `result` are fixed by the `executeDeclarations` and `Block.run` equations.
   - `Step.ordinary` and `Step.procedure` (`ScalarInitializerMainWalk.lean:163-175`) carry an existential `d`, so they need the anchored body too.
3. **Package rows.** Generalize `routine_prefix_fold` to return a chain over all of `history.completions`, and store it in `Program` so `routines` and `library` are determined by it. Because the chain runs over every completion, uncalled routines are covered. Per row it should record:
   - *Expression row:* `BodyAt … body`, `out = h.finish …`, the successor `p.appendRoutine (some f)` and `f.extend …`, and checks `body.result.checks …`.
   - *Ordinary row:* `Installation.Original`, the successor from `physical_ordinary_library`, and checks made of the initializer and output-prefix schemas, the `code.statements.check` obligations, and the return-value obligations. I did not verify that `TerminalAt` exposes a return check list.
4. **Inventory and observations as functions of the reading.**
   - `checks` is spec, then state, then routine rows, then Main declarations, then Main body, with `∀ c ∈ checks, c.InFragment` from the pieces already proved.
   - `execute env := Sequence.executeEffects env.output 0 effects`.
   - `EffectsValid` comes from `Executed.fitted.effects`, so `effects_execution_specified` and `healthy_effects` apply unchanged.
   - Disposition the String endpoint bounds. The old endpoint exported `BodyBounds` and `HeaderBoundsAt`; a grep of the new module families finds no `.stringBounds` or `BodyBounds`. Re-derive them or restate the claim.
5. **Agreement lemma:** two anchored readings give the same `checks` and the same `execute`.
6. **Contract and pipeline** (section 4).
7. **Native-callee composition and aggregate migration**, then switch the root import and the docs in the same change. This is the packed wrapper theorem being assembled separately.

A minor point: `Initialization.evaluated` (`ScalarInitializerApplicationExecution.lean:32`) also has `∃ constants states` under `∀ strings input valid`. The map equalities pin them, so it is low risk, but hoist it if the endpoint names them.

## 4. Reusing the tool contracts without a proof-success assumption

- **Move** `Tools`, `Pipeline` and `BoundedFragment` into a module with no old imports. They are already context-free.
- **Restate `ToolContract` relationally,** in the shape of `Current.ToolContract` (`Current.lean:256`): every clause quantified over `Reads source m`, with `checks` and `execute` taken from `m`. This needs no `Classical.choose`.
- **Keep `boundedProofCompletes` verbatim:** `∀ checks, BoundedFragment checks → ∃ steps, tools.prove checks steps`. Fragment membership of generated checks must stay derived, exactly as `generated_fragment` does it: `generationFaithful`, then `Check.fragment_of_refines`, then the new inventory's `InFragment` theorem.
- **Re-prove `model_tool_contract`** for the new reading. It needs step 5, the same way `Current.model_tool_contract` uses `meaning_unique` (`Current.lean:299-306`).
- **Leave every other premise as it stands:** parse, generation association, fixed-library, build, preservation and realization. No new assumption is introduced.

## 5. Shortcuts to stop

- **Reusing the old contract or source checks.** Do not instantiate `OriginalTools.ToolContract imports.context`, or cite `ApplicationPackageSourceBridge.Actual.CheckedSource`, for the new program. That attaches literal source checks to the old completion model.
- **Choosing a reading.** Do not define `checks` or `execute` by `Classical.choose` or `Nonempty.some` over `∃ code, BlockAt …` or `Nonempty (Program …)`. That selects an arbitrary permissive reading; the preservation premise would then be about an unspecified object, which is a hidden new trust assumption and reopens L1. The old `Context.read` used choice only because `Program.unique` backed it.
- **Quantifying the contract over today's unanchored readings.** If two readings differ observably, the premise is unsatisfiable and the pipeline theorem is vacuous. Failing to prove `model_tool_contract` is the signal.
- **Assuming proof completion** for "generated checks of admitted sources", or widening `Refines` or `InFragment` to make membership go through.
- **Letting the inventory depend on `raw`.**
- **Citing `Executed` or `PrefixFacts` as semantic preservation.** They are safety and typing results.
- **Updating the root or `docs/assurance.md` before steps 1-6.** Until then, keep the old claims labelled as applying to the old model.
