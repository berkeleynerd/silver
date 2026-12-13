# Silver #417 and #511 receipt recheck

I inspected `799835a0fef37fab62121b2b2277c679dd3e83b3`, including `bf2d2d55e1` and `d3b08a0379`. Its `src/` tree matches `02921c309e4c2fc7966f630efad4098619bf7350`. Lean references are under `proof/Silver/`.

**The two earlier counterarguments are addressed. Two boundary details remain on the reviewed commit.** I found no concrete rejection of a genuine producer packet.

1. **Getter acquisition.** `ProtectedReportSites.lean:18–28` requests `reading.acquisitionEdge` for retained locks. For a getter in Main's statement block, `ProtectedEdgeFlags.lean:63–77` requests a second trace ending at the actual acquisition bit, with the getter in its list. That evidence already entails a true bit by `ProtectedEdgeFallback.lean:141–149`. The ordinary procedure block has the same issue. Use the unconditional walks in `ProtectedMainStatements.lean:43–44` and `ProtectedOrdinaryBlockSource.lean:106`. Ask the producer only for membership in their getter lists, then extract the trace internally. The lead's subsequent uncommitted changes in `ProtectedEdgeFlags` and `ProtectedEdgeAcquisition` take that approach.
2. **Name capacity.** `ProtectedAliFormat.lean:98–101` takes `Identities.widths` and `singleton` from the producer. Both compare Silver-computed spellings with its own buffer limit (`ProtectedAliProducer.lean:72–106`, `ProtectedAliEdges.lean:20–29`). Derive them from accepted metadata. Count the equal-length package name in the body and the ordered object and operation spans in the spec (`PackageBindings.lean:167–174,233–245,263–282`, `NamedIdentifier.lean:221–224`). These fit the shared source pool plus five separator bytes. A local needs one span plus six. Distinct expanded names and faithful spelling remain reasonable producer premises.

## What changed

`ProtectedObserved.lean:19–46,62–97,118–131` takes files from a proof identified by the job, generated work and step count. The construction uses the actual proof-step witness. To expose that equality to callers, include the same proof-step variable in the phase sum at lines 108–110. Currently `Run.phases` hides it in a separate existential.

`ProtectedEmission.lean:60–87`, `ProtectedAliProjection.lean:108–123`, `ProtectedAssessment.lean:58–105` and `ProtectedWhyOrder.lean:15–34,69–80` derive both success flags. `ProtectedAliProducer.lean:241–249` requires an emitted locking representative for a retained protected target. `ProtectedAliFormat.lean:119–124` transfers this to the decoded graph. This excludes the earlier no-lock example. Indexed rows, cross-channel agreement, elimination and the Why spelling and label layout remain conditional on the pinned producer. The #511 controls document these shapes.

`ProtectedReportSitesReading.lean:42–125` and `ProtectedReportSites.lean:33–83` derive package, Main and local procedure masks from selected source walks, including calls without lock paths. I found no direct mask premise. The body reconstructions use the documented restricted interpretation. Raw report policy and publication remain separate.

## Scope

Linux source inspection on CPU 3 only. No tests, builds, kernel replay, public join review or full signoff. The lead reported focused `ProtectedEmission` success in `20261213T000222-4a0b50806a4c`. The final module was pending at assignment. Selected GPT-6.3 Astra Max. The visible runtime reported GPT-6 family only. Exact live model, effort, tokens and cost were unavailable.
Elapsed time was 3 minutes 44 seconds, from 00:04:55 to 00:08:39 UTC on 2026-12-13.

## 2026-12-13 follow-up on the three receipt findings

**All three earlier findings are addressed on the inspected inputs.** This was a static review of separate trees. Integrated validation and final PR acceptance remain outside its scope.

1. In `tmp/pr513-ordered-417` I reviewed `a2900a427f4f04a5a1a8089da4860e12d2970b4f` plus its working diff (SHA-256 `ae82d5a947444d97e3b0eba78e6da0010c71b60896d6ef98c7aa8eb43f0f6681`). `ProtectedEdgeFlags.lean` 61–77 uses the getter list from the existing block walk. `ProtectedEdgeSites.lean` 44–90 fixes the readers at every leaf. Both physical machines use `initializerLengths` (`ScalarInitializerMainStatementEntry.lean` 14–16 and `ScalarControlClosedSourceTrace.lean` 26–29). That reader emits a length comparison (`ScalarInitializerLengthRelations.lean` 25–45, 72–74), ruling out the alternate grammar in the ordered review. The getter RHS keeps the package function ID in its occurrence key (`ProtectedGetterAssignment.lean` 15–24 and `ScalarCallOriginalReading.lean` 211–216). A protected ID is inside the catalogue's protected prefix. An ordinary package head must be above it (`ProtectedGetterHead.lean` 12–20 and `ScalarCallableVisibility.lean` 205–211, 234–237). I found no alternative ordinary leaf for the same getter assignment. The producer still identifies a retained getter by membership in the list selected by `Classical.choose`. I found no separate mechanized theorem proving uniqueness or completeness of that list. The walk and flag derivation are internal.
2. At `37e50c184b9c25f1f5c648f73d226d1cd81b12f4` in `tmp/pr513-assess-417`, the sole field of `Identities` is symbol uniqueness. `ProtectedAliProducer.lean` 95–140 derives capacities from the reading. `ProtectedAliWidths.lean` 14–102 counts the package name against its occurrence in the body, leaving the ordered object and operation spans in the specification. It covers singleton, package, local, Main and runtime names. The producer supplies no buffer-width claim.
3. At `c6eee9a822baed6e711b6eb2b9dd4a18bcd3834b` in `tmp/pr513-history-417`, `ProtectedObserved.lean` 104–136 exposes the same proof-step witness in the phase sum, proof invocation and issued packet. `ProtectedCurrentSourceSafety.lean` 83–104 exports this observation on the same reading, artifact and total.

Selected GPT-6.3 Astra Max. The runtime identified GPT-6 only. Exact live model, effort, token use and cost were unavailable. Linux inspection used CPU 7. I ran no tests, builds or proofs.
The observed recheck interval on 2026-12-13 was 00:18:21 to 00:20:34 UTC (133 seconds).
