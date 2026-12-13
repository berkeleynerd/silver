# Independent integrated proof review for PR #513

**Accepted for the protected-object Lean proof and source-correspondence scope
of #417 and #508–#511.** I found no remaining material blocker at
`5cd94615316ad2ce3676d47a52d16e7d4d94d0ca`. I reviewed clean
`tmp/pr513-version-417` at `fa48dece1b1a650b4eddbf61e0c66c2fce29a204`,
base `cccc4f73593ec6b45319c75716618d24f3fe9fd8`. Only six documentation
files differ from the audited proof revision. I checked the integrated
argument against the Oracle, the correspondence requirements in
`docs/protected-objects.md` lines 284–300 and the documented trusted
boundary. Lean references below are relative to `proof/Silver/`.

## Connections checked

- **Admission and declarations.** `ScalarWorkerPackedApplication.lean`
  lines 45–142 compare the complete analysis result for representable
  bundles, including failure of the layout, readers or final guards.
  `ScalarInitializerCurrentTools.lean` lines 33–115 derive a reading and
  ordered initialization from admission. `ProtectedCurrentSourceSafety.lean`
  lines 17–116 bind the actual package result and metadata, checked
  execution, observed route and environment safety to that reading.
  Acceptance supplies neither a caller-selected parse nor a proposed store.
- **Previously missing physical component comparison.** I traced
  `src/silver_output_profile.adb` lines 10187–10280 and 10573–10639 through
  `ProtectedComponentScope.lean`, `ProtectedComponentPhysicalReader.lean`
  lines 15–73 and `ProtectedPhysicalComponents.lean` lines 16–65. The
  nonlocal call with no functions and the component flag set uses the
  selected constraint, masked Integer and Boolean cursor after scoped
  freshness and hiding. The library, source prefix and backing storage
  agree with the enclosing worker. Package entry and continuation establish
  the domain of the protected procedure slot. `ProtectedDeclarationPhysical.lean`
  lines 99–180 and 234–282 preserve the transfer and store through both
  loops, including the failed attempt before the literal check and prior
  metadata on return. `packed_declaration` exposes this physical execution
  even on rejected valid layouts. This closes the earlier finding in
  `endpoint-correspondence-513.md`.
- **All operations.** `ProtectedCurrentActions.lean` lines 24–167 construct
  a table from the original completion rows, including unused operations
  and empty check groups. This supplies an inhabitant for the universal
  table claim in `ProtectedToolSafety.lean` lines 57–86. Its transfer
  (lines 16–39) covers every fitting world, state and input, preserves
  both applicable schemas, confines writes, produces no events and leaves
  getter state unchanged. `ProtectedActionNonblocking.lean` lines 75–111
  cover locals, statements and returns, including untaken arms.
  `ProtectedCurrentSafety.lean` lines 165–258 extend the result to typed
  finite histories.
- **Actual visits.** `ProtectedOperationResolution.lean` lines 51–141,
  `ProtectedGetterReading.lean` lines 43–110 and
  `ProtectedGetterAssignment.lean` lines 11–35 bind the visible completed
  operation, physical actuals and fresh result. In
  `ProtectedEnvironmentOrder.lean` lines 46–152 the ordinary leaf excludes
  a getter head, including the Boolean assignment case. I followed the
  procedure tuple, caller copy-back, branches, loop order, output prefix
  and wrapper expansion through `ProtectedEnvironmentCalls.lean`,
  `ProtectedEnvironmentOutputs.lean` and `ProtectedEnvironmentExpansion.lean`.
  `ProtectedEnvironmentExecution.lean` lines 43–100 use the elaborated
  globals and the same Main runtime for every argument list. Each reached
  acquisition has a caller, ordinal, state, inputs, return and priority
  evidence. Ordinary writes may intervene. The runtime observation retains
  invalid arguments and specified external failures.
- **Coverage and discharge.** The component checks precede the original
  inventory. `ProtectedToolDomain.lean` lines 23–112 enumerate elaboration,
  Main, each routine and action, and syntactic calls and acquisitions.
  `ProtectedToolSafety.lean` lines 90–207 prove their semantic content
  and finite discharge independently of report pruning.
  `ProtectedToolPipeline.lean` lines 38–96 index scalar checks by occurrence.
  External generation must account for each occurrence by refinement or
  elimination and retain every required structural duty.
  `ProtectedToolAssurance.lean` lines 82–112 combine these on one job.
- **Driver and receipt.** I compared `ProtectedToolSelection.lean` lines
  45–78 and `ProtectedToolProject.lean` lines 120–253 with
  `src/silver.adb` lines 140–251 and 556–703. The declared singleton selects
  the configuration. The job keeps the original slices, six runtime units,
  GPR and both commands. `ProtectedObserved.lean` lines 93–136 extract
  the generated workload and proof step from the run supplying the artifact
  and total steps. The packet belongs to that invocation. I traced the
  indexed phase copies and grouped ALI rows, direct and runtime site masks,
  locking rows and located Why work order through `ProtectedEmission.lean`,
  `ProtectedAssessment.lean`, `ProtectedAliProjection.lean`,
  `ProtectedReportSites.lean` and `ProtectedWhyOrder.lean`.

## Conditions and limits

The result retains the documented physical worker execution and native
contract interpretations, primitive frontend and unit meanings, and the
single environment caller with runtime exclusion, visibility and target
priorities 48 and 97. It makes no scheduling claim. External assumptions
include faithful complete generation and static elimination, solver and
library completion, compilation preserving and realizing the process result,
stable workspace, producer identities and formats, phase agreement,
retained original sites including getter selection, and Why locations and
agreement. `ProtectedToolModel.lean` supplies a consistency witness for the
abstract tool contract. Full physical worker inhabitation and real producer
behavior remain separate. The driver projection reaching publication does
not certify raw report policy, flow checks or publication effects.

## Independent evidence check

I matched the SHA-256 of the event stream, evidence and log in Linux x86-64
run `20261213T054545-6beb9dc55f9c` to `lead-lean-513-39.json`, all 3,044
input hashes to tracked candidate bytes and both tools to their recorded
hashes. The input digest was
`b1d60268c4be16633902fe9c9e91d79b23dff214d27bf0e5512c90225f031f28`.
All 2,934 workspace hashes, including the 44 generated modules, and both
tool hashes match the focused endpoint run `20261213T054016-7327423e5cd7`.
All 17,462 focused artifact entries agree with the complete manifest.

The complete workspace module set, evidence module set and fresh audit log
agree on all 2,932 modules, including the repaired declaration, component
and public endpoints. Lean 4.34.1 built `Silver.Audit` incrementally and
audited 280,676 declarations with only `propext`, `Classical.choice` and
`Quot.sound` reported. Both phases exited zero. The run used three workers
on guest CPUs 0, 1 and 4, one thread per process and a 16,384 MiB configured
threshold. There was no clean rebuild or independent kernel replay.

Review ran 05:48:35–05:54:37 UTC on 2026-12-13 (6 minutes 2 seconds).
GPT-6.3 Astra Max was selected. Live backend and effort, token usage, cost
and separate CPU telemetry were unavailable. Static shell inspection used
guest CPUs 0, 1, 4 and 7 and a 65,536 KiB stack limit. I started no builds,
proofs, tests or workers and made no tracked changes or publications. This
verdict leaves native verification, regressions, documentation and platform
coverage to their respective reviews. It grants no delivery or merge approval.
