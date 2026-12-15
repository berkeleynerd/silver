# Current Main agreement from reached package history — #509 / #510

This follow-up to structural export commit `46c4fc659f` adds only
`proof/Silver/ProtectedApplicationMainHistory.lean`. It retains the executable
specification-position guard when composing the Current wrapper, so the
initialized specification and complete package-unit history can be constructed
at the actual reached Main call.

`Current.package_main_history_congr` supplies its agreement premise with a
`Current.ParsedPackage` containing the original reader equalities, accepted
specification and unit, initialized private origin, full `PackageUnit.History`,
both frame guards and the completion guard. Its result is the arbitrary result
of the left Main callback; the `main` equation is reflexive. It therefore covers
Main rejection as well as acceptance. The agreement is needed only after the
actual source, budget, specification and unit guards reach that call.

`Current.package_main_history_native` carries the same equation through
`Native.analyzeBody_meaning`, with arbitrary native scratch locals. Neither
theorem assumes semantic `PrefixFacts`, a final Main-acceptance certificate or
agreement at arbitrary parser frames. The existing APIs, native source,
source-shape pins, domains and proof limits are unchanged.

The implementation follows the established Current history construction;
`Specification.readPackage_initialized` and `Current.readUnit_history` provide
the two histories. The private bounded congruence helper retains the nonzero
specification cursor that the existing, less-specific congruence helper does
not pass to its premise.

Focused Linux x86-64 run `20261211T183916-95236f21263b` passed on its first
attempt. It built `Silver.ProtectedApplicationMainHistory` and freshly audited
**123,809 declarations / 1,668 modules**, using only `propext`,
`Classical.choice` and `Quot.sound`. All **2,809 captured inputs** and **2,701
prepared workspace inputs** match. Build time was 57.762 s, audit time 5.081 s,
and managed elapsed time 95.186 s. This focused result does not replace the
complete protected-object checkpoint or independent delivery review; independent
kernel replay was not requested.

The run used pinned Lean 4.34.1, CPUs 2,3, two Lake workers, two Lean process
threads and 16,384 MiB per process. The command was launched under `taskset` in
this isolated validation lane; the managed start record confirms affinity 2,3.
No separate per-thread snapshot was captured for this short run. The terminal
was collected and the lane released; the native and operations lanes were left
to their owners.

- [Successful receipt](main-history-evidence.json), [log](main-history.log) and
  [managed events](main-history-events.jsonl).
- [Input comparison](input-comparison.json) identifies every captured input
  and confirms the prepared workspace comparison.
- [Structural export checkpoint](../current-exports/README.md) retains its
  original evidence scope. Its unchanged helpers are also freshly audited in
  this follow-up's larger import closure. Operations imported that dependency
  as `60ad97ca5f`; this follow-up is a separate commit.

The authoritative output Ada SHA-256 remains
`770556666d215208685c33c1c422802313084862124bdcc22aa328387b10dba8`.

The work category is proof/source integration, for which project policy
specifies Astra Max. Actual runtime model/effort and token/cost telemetry are
not exposed. No independent delivery review, feature closure, publication or
merge is claimed. The harness goal is null; CLI memory was not updated. Parent
operations retains the integration and issue-status handoff.
