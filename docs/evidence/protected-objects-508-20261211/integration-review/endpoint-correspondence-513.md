# PR #513 independent review of source correspondence and the packed endpoint

Reviewed draft #513 for #417 on the clean Linux checkout `tmp/pr513-version-417`
at `31bab5cd69074d4f72074aa578521672fd31b290`, base
`cccc4f73593ec6b45319c75716618d24f3fe9fd8`. The last Lean change was
`b7707964a9e6c40bb411bb5391dd780a7979cbff`. Lean references below are relative
to `proof/Silver/`.

## Blocking finding for #509 and #510

The public packed proof still needs to connect private component declarations
to the selected physical Integer and condition workers. The current equality
compares two uses of the same model callbacks at this site. I found no evidence
of a wrong native result. The gap concerns the source correspondence required
by `oracle.md` lines 7–14 and 26–29 and `docs/protected-objects.md` lines
284–300, under the reader premises in `docs/trusted-boundary.md` lines 1658–1695.

1. In `src/silver_output_profile.adb` lines 10615–10629 the private loop calls
   `Package_Object_At (Text, Inner, Info, Protected_Component => True)` before
   checking progress, constancy or `Component_Literal`. This includes the
   last attempted component on a rejected prefix. Lines 10187–10190,
   10217–10246 and 10273–10280 leave `Local` false. Scoped freshness and
   `Hide_Outer` precede `Scalar_Constraint_At`, the declaring-name-masked
   `Read_Integer_Expression` with `Elaborating => True`, or
   `Boolean_Initializer(..., No_Functions).After`. The latter must agree with
   a separate static Boolean read. `ScalarInitializerPackageObjectNative.lean`
   lines 46–75 and 90–109 select the corresponding nonlocal base slots.
2. Follow `ProtectedCurrentSourceSafety.lean` lines 17–58 and 68–111 through
   `ScalarWorkerPackedApplication.lean` lines 19–40. In
   `ProtectedPhysicalSpecification.lean` lines 24–41 and 95–118, the ordinary
   object and subtype slots use the selected workers. The protected branch
   calls `Specification.Native.modelProcedures`. Its `protectedSpec` is
   `read reader` in `ProtectedPackageIteration.lean` lines 79–80. This uses
   `componentStep (modelReaders reader)` in `ProtectedSpecificationExecution.lean`
   lines 104–132 and hence `readComponent` in `ProtectedSpecification.lean`
   lines 65–78. `ProtectedDeclarationNative.lean` lines 46–55 and 126–136
   also interpret the marked component call with this same function.
3. `ProtectedComponentObjectExecution.lean` lines 16–19 prove the protected
   object tree equation with `run {other with base := modelObjectCalls reader}`.
   That update replaces the base even if the caller supplied worker callbacks.
   `ApplicationPackageDeclarationsModel.lean` lines 129–147 choose
   `scalarConstraintAt`, `ScalarExpression.read` and `booleanInitializerAfter`
   (see `ComposeDeclarationAdmission.lean` lines 456–459). The separate
   static Boolean reader is connected in `ScalarInitializerPackedContext.lean`
   lines 25–40. Its comparison alone cannot establish the earlier cursor read.
4. `ScalarWorkerPackageGlobalReader.lean` lines 18–26 and 48–51 supply the
   physical fields, but `read` leaves the protected flag false.
   `ScalarWorkerPackageGlobalObjects.lean` lines 147–197 and
   `ScalarWorkerPackageGlobalAgreement.lean` lines 17–51 cover the ordinary
   freshness and hiding path. `ScalarWorkerPackageSpecification.lean` lines
   36–55 apply that result to ordinary objects. The protected case in
   `ProtectedPhysicalSpecificationDomains.lean` lines 14–46 preserves the
   public frame on return. It never enters the private loop. I found no
   compensating comparison in `ProtectedCurrentPhysicalReads.lean` lines
   392–443. The earlier ordinary case and its required check are described
   in `docs/reviews/review-scalar-endpoints-20261202/followup-175e57e90b.md`
   lines 7–15.

### Proposed repair and checks

For every reached component invocation, derive equality of these results for
the same library, static reader, source, backing storage, inner frame and
metadata, including failure.

```lean
PackageObjectNative.run
  (PackageGlobals.calls lib.toPhysicalWorkers reader backing
    (PackageGlobals.flag lib.toPhysicalWorkers backing))
  text inner info false PackageNoCalls.noFunctions true =
  ⟨Specification.readComponent reader text inner info, PackageBindings.emptyStateSet⟩
```

Generalize the component projection over the base callbacks. Reuse the typed
suffix in `ScalarWorkerPackageGlobalObjects.lean` lines 104–143 and the
constraint, masked Integer and Boolean comparisons in
`ScalarWorkerPackageCompletionReader.lean` lines 28–31,
`ScalarWorkerPackageGlobalOperands.lean` lines 13–22 and
`ScalarWorkerPackageGlobalCondition.lean` lines 217–244. Establish the
reader frame, scope and name conditions **after** `Hide_Outer`. Useful starting
points are `ProtectedComponentInitialValues.lean` lines 47–55, 95–100 and
116–125, `ApplicationPackageGlobalShadowHistory.lean` lines 69–112 and
`ApplicationPackageDeclarationDomains.lean` line 102.

Carry the result through the private loop into `packed_declaration` or a
worker-backed `selected_equal`, retaining preceding metadata on rejection.
Keep the current language and external premises. Suggested controls include a
component shadowing an export, explicit Integer bounds, a prior private Boolean,
and a malformed final declaration such as a missing semicolon.

## Other conclusions from static inspection

- **Full-source extraction.** The change in `ComposeHelperSourceCandidate.lean`
  lines 146–164 proves the local rendering equality for `Concatenated_Last`
  and still checks the full extraction against that part via
  `Eq.trans (by decide +kernel) concatenated_last_part`. The scanner requires
  a singleton match in `ComposeBooleanDeclarationSource.lean` lines 14–39.
  The header remains checked at lines 248–250 and 263–280 of the candidate.
  Source inclusion, checked tokenization, all 13 parts and the consumer
  survive through `OutputProfileBodySource.lean` line 9, `OutputSourceBridge.lean`
  lines 119–155, `ReviewedOutputShape.lean` line 7106 onward,
  `ComposeSourceChecks.lean` lines 74–77 and `ComposeSourceBridge.lean` line
  82. The rendering in `ComposeStringNative.lean` lines 173–208 follows the
  Ada body at lines 2548–2574, including the null-left result, endpoint
  guards and the zero-minimum join. I found no weakening in this change.
- **Reading and execution.** `ScalarWorkerPackedApplication.lean` lines 45–142
  compare the whole analysis on representable bundles including rejection,
  subject to the callback choice above. I found no further gap in the inspected
  completion, Main and signature comparisons (`ProtectedPhysicalUnit.lean`
  lines 19–60, `ProtectedCurrentMain.lean` lines 20–34 and 68–89,
  `ProtectedSignatureReaders.lean` lines 43–55). The admitted analysis supplies
  the reading and initialized state through `ProtectedCurrentProgram.lean`
  lines 24–47 and `ProtectedApplicationAdmissionHistory.lean` lines 79–102 and
  142–185. `ScalarInitializerCurrentToolAgreement.lean` lines 14–25 use
  uniqueness for checks, effects and observations.
- **Tool path.** `ProtectedToolSelection.lean` lines 45–59 and
  `ProtectedToolProject.lean` lines 29–34, 120–155 and 177–253 tie selection,
  the long-name fallback, unit slices, runtime, project, configuration and
  commands to the job. `ProtectedToolDomain.lean` lines 23–30, 60–64 and
  78–112 and `ProtectedToolSafety.lean` lines 21–175 and 189–207 include
  elaboration, Main, unused routines, actions and potential calls and locks.
  `ProtectedToolPipeline.lean` lines 38–73, 83–96 and 113–145 and
  `ProtectedToolAssurance.lean` lines 82–112 connect structural generation,
  refinement or justified elimination, source checks and proof completion.
  `ProtectedObserved.lean` lines 93–136, `ProtectedToolNative.lean` lines
  140–169 and `ProtectedEnvironmentExecution.lean` lines 43–100 retain the
  artifact, step count and runtime for the given arguments.
- **Premises.** Full physical reader interpretation and native contracts
  remain external. Solver, complete generation, producer, workspace, runtime
  and compiler preservation assumptions remain material. Preservation concerns
  the process result. The modeled tool witness does not certify a real
  producer, raw reports or publication.

## Review scope

Inspection ran on 2026-12-13 from 04:30:44 through 04:36:35 UTC
(5 minutes 51 seconds). The reviewed checkout remained clean at the same SHA.
Independent static review only. No builds, Lean or native proof runs, tests,
external requests, tracked file changes or publication were performed.
This review grants no integration, platform or delivery approval.
The selected assignment was GPT-6.3 Astra Max. The live catalog listed
GPT-6.3 Astra and GPT-6.2 Sol. Live backend and effort, token usage, cost and
separate CPU accounting were unavailable. Shell inspection used guest CPUs
0–7 with a 65,536 KiB stack limit.
