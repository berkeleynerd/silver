# Silver #417 ordered execution and completion recheck

I reviewed early findings 2 and 3 at `3add9466ad026979df9593b35513bd69c6cc4956` in `tmp/pr513-history-417` against the Oracle and `docs/protected-objects.md` 145–192, 194–225 and 278–296. Lean filenames are relative to `proof/Silver/`.

## 2. One material gap remains in the statement of the trace

The proof constructs the intended getter visit in `ProtectedEnvironmentTraversal.lean` 43–49. However, `BasicAt.ordinary` in `ProtectedEnvironmentOrder.lean` 17–20 can choose its own scanner positions, static bodies and length grammar. It emits no visit. The public `EnvironmentRun` takes the resulting `Order` and expands its visits ( `ProtectedEnvironmentExecution.lean` 43–64). This permits an omitted acquisition even while the actual assignment executes.

Consider a Main with a visible String S, a mutable Boolean B and an eligible Boolean getter, in this order.

```ada
B := S'Length = 1;
B := P.N.Flag;
```

Use the first assignment cursor for the ordinary witness of the second statement. Both targets are the same Boolean slot (`PredicateFunctionCallReadings.lean` 391–396). Let a synthetic `ConditionGrammar` return the second getter’s exact Boolean reading at the first RHS cursor and nothing elsewhere, with `At` its graph. The only constraints are recognition and cursor bounds. The later getter ends after that cursor and inside the file. Its semicolon stops the Boolean chain (`ScalarCallReachedChain.lean` 94–97, 122–127, 175–177). The first RHS selects the supplied length reader (`ScalarCallMixedClassification.lean` 71–73, `ScalarCallReachedReaders.lean` 50–64). The ordinary Boolean assignment accepts that reading, checks mutability and forward progress and consumes the later semicolon (`ScalarCallMixedAssignments.lean` 45–55, 98–100, 122–124 and `ScalarCallMixedStatements.lean` 129–142). Its runtime condition still runs the real getter. The two empty visit lists can expand to no acquisitions (`ProtectedEnvironmentExpansion.lean` 58–60). This is a static counterexample to trace specificity. I found no corresponding defect in native execution.

**Focused repair.** Require the ordinary witness to use the physical length grammar and static bodies. Derive the basic-leaf alternatives recursively from the existing `FullMaskTrace`, whose lengths family is fixed even inside loops (`ProtectedControlMaskTrace.lean` 14–32, 48–57, `ProtectedMainStatements.lean` 37–43, `ProtectedOrdinaryBlockSource.lean` 99–106). For a getter, invert the successful assignment using `ProtectedEnvironmentOutputs.lean` 16–46 and `ProtectedEnvironmentCalls.lean` 36–70. This only needs the incoming globals to fit. Check that the second assignment above forces a singleton visit.

I found no further material issue in the requested paths. `ProtectedEnvironmentMain.lean` 15–39 and `ProtectedEnvironmentExecution.lean` 74–100 recover the same initialized execution and result for each argument list. `ProtectedEnvironmentCalls.lean` 89–128 fixes copy-in, entry, copy-back and effects. `ProtectedEnvironmentDispatch.lean` 30–84 and `ProtectedEnvironmentWrapper.lean` 19–82 recover the source wrapper on its full incoming frame. Ordered prefix rows are fixed by `ProtectedOrdinaryOutputSource.lean` 58–92 and `ProtectedEnvironmentOutputs.lean` 48–125. Selection and iteration use the actual branch and restored binder (`ProtectedEnvironmentTraversal.lean` 59–123, `ProtectedEnvironmentLoops.lean` 13–33). Each retained acquisition has both `ActionAt` facts (`ProtectedEnvironmentActions.lean` 41–62, 67–124). Final direct edges follow from source masks for both arms, the loop body and prefix rows (`ProtectedEdgeTrace.lean` 102–118, `ProtectedEdgeOrdinary.lean` 52–74, `ProtectedEdgeReading.lean` 18–25, 58–72). `ProtectedEnvironmentSafety.lean` 24–29 supplies the edge premises.

## 3. Public completion field corrected

`ApplicationPackageSourceActual.lean` 45, 66 exposes `ApplicationPackageBodiesSourceChecks.lean` 18–25, 34–35. It uses `Completion.original_prefix` with current calls, continuation and run, including early exits (`ProtectedCompletionPrefix.lean` 16–25, 62–77). This agrees with the current physical route in `ScalarWorkerPackageCompletionReader.lean` 112–124.

## Review record

Selected tier was GPT-6.3 Astra Max under AGENTS.md. The visible runtime identifies GPT-6 only. Exact runtime model and effort, token usage and cost were unavailable. Static Linux source inspection used CPU 7. No native runs, proofs, builds or tests. This excludes the separate join and receipt validation and uncommitted changes. No final acceptance claim.

The observed interval on 2026-12-13 was 00:05:12 to 00:08:55 UTC (223 seconds).

## 2026-12-13 addendum on finding 2

**The ordered execution gap is closed at `a2900a427f4f04a5a1a8089da4860e12d2970b4f`.** In the two assignments above, the source of the second supplies a `GetterHead` for its exact file, catalogue, context and decoded statement (`ProtectedApplicationBasicComposition.lean` 88–105, `ProtectedEnvironmentTraversal.lean` 44–50). The alternate length grammar can no longer justify an empty visit list. The ordinary constructor requires the negation of that same fact independently of its cursor and grammar. `BasicAt.getter_required` forces one getter visit (`ProtectedEnvironmentOrder.lean` 49–90).

The successful assignment determines the evaluated arguments and value in its incoming frame (lines 14–44 and 94–127). The ordinary traversal also applies this test (`ProtectedEnvironmentTraversal.lean` 27–33). `Order` preserves the visit in sequence (lines 132–152 of `ProtectedEnvironmentOrder.lean`). The wrapper alternative applies only to procedure visits. Expanding this getter requires a corresponding acquisition with both schema judgments (`ProtectedEnvironmentExpansion.lean` 58–69, `ProtectedEnvironmentActions.lean` 22–50).

This disposition covers ordered execution only. I flagged a separate question for receipt review about completeness of the list selected by `Classical.choose` in `ProtectedEdgeFlags.lean` 64–77. The join and receipt, and final acceptance, remain outside this recheck.

Static Linux inspection used CPU 7 in `tmp/pr513-ordered-417`. The selected tier was GPT-6.3 Astra Max. Only GPT-6 was visible at runtime. Exact model, effort, token usage and cost were unavailable. I ran no tests, builds or proofs. The lead reported focused `ProtectedEnvironmentSafety` success `20261213T001210-9ba7dc75bb7e`, a fresh audit of 132292 declarations and 3036 matching inputs. I did not independently verify that run.

The observed recheck interval on 2026-12-13 was 00:14:08 to 00:16:00 UTC (112 seconds).
