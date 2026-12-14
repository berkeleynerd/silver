# Independent delivery review for #417 and PR #513

**I accept the implementation and Linux x86-64 assurance for #508–#511.
Publication requires a documentation correction.** I reviewed candidate
`5e8a4a7a2e472e8a54b349bb519e18dc04624581` against the Oracle and the
parent and child criteria. I found no outstanding implementation, proof
or validation blocker for one protected object with the environment task
as sole caller. The owner retains the merge decision. Keep #417 open
through verified integration on main.

## Publication condition

At this revision the catalogue table in `language.md` near line 2032 omits
`library_level_protected_objects` before excluding all other constructs.
The actual catalogue and compiler include it. Lines 2123–2143 restrict
application safety records to five classes and omit the protected owner.
Include the singleton and its operations in package coverage and the
proved Main `VC_CEILING_PRIORITY_PROTOCOL` when the retained acquisition
analysis requires it. Align the generic report and source descriptions in
`docs/assurance.md` and `docs/trusted-boundary.md` with their protected
sections, including the package snapshots and separate compiler-owned
configuration. These corrections describe the implemented policy and
require no change to the governed inputs.

One precision note concerns the delivery summary in `docs/protected-objects.md`.
Both checks reject missing mandatory witnesses and unproved records even
on a successful tool exit. Variable arithmetic sites rely on faithful and
complete generation. The independent auditor also compares the reports
with SARIF and summaries. The [capacity account](../../../protected-objects-report-capacity.md)
already states this limit.

## Basis for acceptance

- **#508 and #509.** I compared the language rules, catalogue, native
  declaration and call readers and driver with the [integrated source
  review](integrated-proof-review-5cd946.md). `PackedApplication.analyze`
  compares the full admission result on representable bundles, including
  rejection. `Context.reading` derives the original declarations, initial
  store and program from acceptance. The physical comparison includes
  hidden names and failed private declarations. The driver selects the
  profile from the declaration, preserves the three author units, six
  runtime files and configuration, and shares one project path for proof
  and build. I accept the reviewed capacity, [physical filename and owner
  repair](filename-review-514.md) and #516 and #529 corrections.
- **#510.** I traced `packed_safety`, the action transfer, ordered
  execution and tool inventory against the [execution review](execution-review-513.md).
  Full-domain transfers cover unused operations, private writes, read-only
  getters and outputs. Actual Main and wrapper visits include output
  prefixes, branches, loops, input values and copy-back. A selected Boolean
  getter cannot disappear into an ordinary assignment. Call-free actions
  prevent blocking and nested acquisition. The static 48 ≤ 97 comparison
  needs no kernel priority boost. The source inventory discharges in finite
  steps independently of report pruning. Generated scalar occurrences need
  refinement or elimination, and structural duties remain required.
  The original job links proof, issued packet, artifact and execution.
  These joins address #520–#523.
- **#511.** I accept the [finding dispositions](../../../protected-objects.md#review-findings-and-repairs)
  for #517–#519 and #524–#528, including owner and site checks, retained
  calls, assumption sets, patch compatibility, stack controls and advisory
  classification. I inspected the only later Ada and Lean changes to the
  integrated proof revision, four corresponding header edits for #530,
  and the compiler budget and #531 cache separation. The [helper review](independent-530.md)
  and [terminal audit](native-full-531.md) cover the independent checks.
  The five remaining contextual notices are for pre-existing helpers.

## Evidence and limits

The source, proof, scripts, catalogue, samples and tests match
`006bd7af114ff5feadc709bc6dd4d4e1a5884c5d`. I rehashed all 156 tracked
native inputs against the build, protected reader focus and full run and
all 3,044 Lean inputs against the candidate. I matched the receipt hashes,
all 84 archived report hashes and the Lean module list to the audit log.
Run `20261213T223647-e51b206cfa2b` completed with 2,324 flow and 20,980
proof checks in 82 units. The declaration equality passed in the fresh
policy cache. Both prior failures remain recorded. [Lean 4.34.1](lean-complete-531.json)
used an incremental build and fresh audit of 2,932 modules and 280,676
declarations with only `propext`, `Classical.choice` and `Quot.sound`.

I checked all eight credited regression journal and log hash pairs and
the [984 assignments in 70 modules](independent-984.md). Both extracted
tutorial programs are unchanged. The Rosetta tree and index match
`6cd09582da`. The manifest covers 97 ordinary programs, the saturating
counter, nonblocking mailbox and Singleton. Direct and wrapped calls to
the same initialized object satisfy the captured Singleton task. I accept
the #515 promotion to Stage 1 at rank 90. The public board update remains
part of delivery.

The [documented premises](../../../trusted-boundary.md#library-level-protected-object-boundary)
include the frontend and verified worker interpretations, genuine producer
output and retained sites, external solver completion and compilation,
stable workspace, adequate resources and runtime elaboration, exclusion
and visibility. The projected driver theorem leaves raw report gates and
publication effects to separate checks. This review covers no author
tasks, waiting entries, clocks or scheduling guarantees under #418–#421.
Native macOS validation remains independent.

This was a static integration review using the scoped reviews and retained
evidence. I launched no builds, proofs, tests or kernel replay. Detailed
raw native provenance review is separate. The observed review interval
included 06:20:40–06:25:53 UTC on December 14, 2026, at least 313 seconds.
GPT-6.3 Astra Max was selected. The runtime identified the GPT-6 family
only. Exact variant, effort, token usage and cost were unavailable.

## Follow-up on the documentation correction

**The publication condition and precision note are resolved. I accept
the corrected candidate for publication on PR #513.** The owner retains
the merge decision. The five-file diff from the reviewed candidate to
`c524313cea7353cf1a71d72aa1b95e5f65793e26` matches `conditions.patch`
with SHA-256
`f1f497a91357199f6696b88458210da8e9053bbd8510d0c8ffbd37fabefd9167`.

`language.md`, `docs/assurance.md` and `docs/trusted-boundary.md` now
agree on the singleton and unused operation coverage, the conditional
Main ceiling witness and its ownership. The source descriptions distinguish
the original package snapshots from the compiler-owned configuration.
`docs/protected-objects.md` separates mandatory witness checks from the
producer premise for variable arithmetic sites. The [native account](native-full-531.md)
separates the body coordinates from the 22 unchanged specification coordinates.

I reviewed only this documentation diff. The governed inputs are unchanged.
The correction adds no proof obligations and requires no validation rerun.
I ran no builds, proofs or tests. The observed follow-up interval on
December 14, 2026 was 06:26:34–06:27:11 UTC, 37 seconds. GPT-6.3 Astra Max
was selected. The runtime reported only the GPT-6 family. Exact variant,
effort, token usage and cost were unavailable.
