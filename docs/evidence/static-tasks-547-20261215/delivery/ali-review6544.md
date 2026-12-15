# Independent ALI review for #418 and #550

On 2026-12-15 I reviewed `6544d3b1f66f38011d0fc0230006a05889f88520`
from `tmp/static-task-prefix-418` for draft PR #553. All references are
to that commit. Lean filenames are relative to `proof/Silver`. The native
reader below is `src/silver_static_task_evidence.adb`.

**Verdict.** The source addresses finding 1 in `followup-proof.md` and the
ALI path guards in finding 3. I found no blocking mismatch for supported
producer files. This verdict covers the source argument only. I ran no
builds, tests, native proofs or Lean checks. Successful elaboration,
the source equalities and the complete assurance checks remain unverified
here. The review grants no waiver under `oracle.md:7–14,24–29`.

## Correspondence

* `StaticTaskAliProgram.lean:38–78,136–151,197–234` runs
  `Native.readUnit` for Main and then the package. The proof uses
  `Native.refines` twice. `StaticTaskAliNative.lean:82–101,119–158`
  obtains the two results from the paired loop, section transitions and
  final coverage on `Graph.Printed`. The source reconstruction uses these
  fragments and the selected calls in
  `StaticTaskGraphSource.lean:103–108,126–128,159–205,231–237,292–350,385–409`.
  The two included sources are the actual Ada files in
  `TaskEvidenceBodySource.lean:5` and `TaskEvidenceSpecSource.lean:5`.
* I checked the word and row representation against native lines
  70–120 and 296–331. `StaticTaskAliBytes.lean:22–105,228–286,288–371`
  keeps mathematical words. For each of the first five positions,
  `append_pending` preserves the active captured prefix and overflow bit.
  Completed fields are recaptured from those words. The counter is
  represented by the length capped at six. `count_enter` states the update
  separately. The header reads at most five positions. Graph lookup checks
  the capped arity before matching four or five fields
  (`StaticTaskAliRows.lean:31–64,198–245,253–305`). This is a reviewed
  representation of live data. No equality of unused array storage is
  needed. The byte proof covers quoted and unquoted absolute dependencies,
  high bytes after spaces, line reset, LF and simultaneous EOF with a
  pending word. It imposes no bound on unrelated fields.
* Against native lines 146–278, the section destinations, ignored rows,
  selected records and final marker agree. See
  `StaticTaskAliRows.lean:149–196,307–375,430–508` and
  `StaticTaskAliNative.lean:26–69,110–140`. The two premature-header
  cases fail at `StaticTaskAliRows.lean:247–251`.
  `StaticTaskGraph.lean:64–112,164–218` and
  `StaticTaskAliRows.lean:89–130` retain separate instance, direct and
  lock flags per worker, including when workers share a target.
* Against native lines 341–367, `StaticTaskAliProgram.lean:80–113,130–195`
  checks the directory and all four paths separately from successful I/O.
  It derives stem bounds and recomputes the stem from the original span.
  `StaticTaskProjection.lean:60–66,98–155` derives the inventory check
  and capacities and uses these reads for the issued observation.
  `StaticTaskWidths.lean:57–90,114–176` links each call to its selected
  declaration and bounds expanded names. This covers the inspected
  inventory generally, including long names and shared targets.

## Producer boundary

The proof requires authentic matching phases, the declared layout, distinct
expanded owners, compatible and equal releases, and equal specification
checksums. File availability and path validity remain external.
The scope agrees with `docs/protected-objects.md:422,427` and
`docs/assurance.md:342–359`. It excludes a general classification of
corrupt files and the independent raw report audit.

**Minor documentation suggestion.** At `docs/trusted-boundary.md:471–489`
explicitly say that a worker's direct row precedes its locking row.
`StaticTaskGraph.lean:254–260` requires that producer ordering and native
line 258 enforces it. Other workers' rows may interleave. The formal
premise is already explicit in `StaticTaskAli.lean:253–269` through
`Emitted`. I found no evidence of a contrary supported producer output.

The lead selected Astra Max for this assignment. Independent live setting
confirmation, elapsed time, token counts and cost were unavailable to me.
I changed only this review.
