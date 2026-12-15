# Current specification export facts — #509 / #510

This bounded dependency supplies the structural export contract required by
Current Main integration. It is based on operations commit
`5b98de12abc115db8d9b23c80178edd292ff35f4`, in the isolated
`proof/protected-exports-509` branch and `tmp/protected-exports-509` worktree.

`read_exports` in `ProtectedSpecificationPost` exposes the existing proof that a
successful protected declaration changes only the public frame's hiding and
cursor. `ProtectedSpecificationExports` follows the actual `packageStep` and
`packageLoop`, including ordinary declarations, protected declarations,
completion and rejection. Its `readPackage_exports` theorem requires no
acceptance, valid-text, incoming-metadata or semantic callable-prefix premise.
It derives all three original Main interfaces:

- `ApplicationPackageMain.ExportFacts.Values`: exact scalar elaboration and
  empty local function/procedure catalogs.
- `ApplicationPackageRoutineClosedFrames.Tables`: no dynamic String, String
  names or array names.
- `ApplicationPackageMain.RuntimeArraySeed.Seed`: the entire array environment
  is empty, including backing values and count.

`ProtectedApplicationExports` transfers these facts through `PackageHistory`
and `Current.ParsedPackage`. Consumers use `parsed.export_values`,
`parsed.export_tables` and `parsed.export_seed`; `parsed.exports` supplies their
combined `Specification.Exports` contract. No semantic `PrefixFacts` assumption
is introduced. The protected callable-prefix fold and complete Main/worker
installation remain separate integration work.

Only these three proof files change. Oracle, language membership, native source,
source-shape pins and proof limits are unchanged. The actual output Ada source
on this base has SHA-256
`770556666d215208685c33c1c422802313084862124bdcc22aa328387b10dba8`.

## Validation record

Focused Linux x86-64 run `20261211T183319-cdc4051f741a` passed both
`Silver.ProtectedSpecificationExports` and `Silver.ProtectedApplicationExports`
and freshly audited **111,794 declarations / 1,529 modules**. Only `propext`,
`Classical.choice` and `Quot.sound` were used. All **2,808 captured inputs** and
**2,700 prepared workspace inputs** match this checkout. Build time was 5.791 s,
fresh audit time 4.735 s, and managed elapsed time 36.316 s. This is focused
validation, not the complete feature checkpoint; independent kernel replay was
not requested.

The isolated tool installation was bootstrapped with pinned Lean 4.34.1.
Validation used CPUs 2,3, two Lake workers, two Lean process threads and
16,384 MiB per process. The [thread observation](thread-affinity.json) records
the live Lake process with all observed threads confined to that mask. Native
report CPU 4 and operations CPU 6 were left to their owners. The terminal has
been collected and CPUs 2,3 released.

- [Successful receipt](export-facts-evidence.json), [log](export-facts.log) and
  [managed events](export-facts-events.jsonl).
- [Input comparison](input-comparison.json) verifies every captured input and
  records the prepared workspace comparison.
- [Cache reuse](cache-reuse.json) records the quiescent source run,
  `20261211T162550-ee3c16767bed`, matching module/dependency inputs and generated
  certificate recipes. All 6,090 copied compiled Lean artifacts matched that
  retained receipt. The differing output-body binding is outside this import
  closure and was not reused. The complete copied-artifact inventory remains
  in the shared coordination directory at the recorded path and digest.
- [Diagnostic checkpoint](diagnostic-checkpoint.json) retains the failed
  attempts and the focused adapter repair preceding the successful run.

Three earlier focused attempts failed and their successful dependency builds
were retained:

| Run | Failure and repair | Build seconds | Evidence |
| --- | --- | ---: | --- |
| `20261211T182213-ed37029e30fa` | New theorem's multiline record-update syntax; use an indented field block | 482.513 | [Log](attempt-1.log), [events](attempt-1-events.jsonl) |
| `20261211T183105-2e8e3369f675` | Existing protected names shadowed `initialState` and `Step`; qualify `Compose.initialState` and use private `ExportStart` / `ExportStep` | 18.500 | [Log](attempt-2.log), [events](attempt-2-events.jsonl) |
| `20261211T183219-b38ac5d72089` | Structural module passed, but the history adapter rewrote inside an unreduced match; apply `history.evaluated` directly after rewriting entry | 6.769 | [Log](attempt-3.log), [events](attempt-3-events.jsonl) |

No domain, contract, algorithm or proof-limit change was needed for those repairs.
The second attempt's `sorry` diagnostic was a consequence of prior elaboration
errors, not a source placeholder. The final fresh audit passed.

The selected work category is new proof/source integration, for which project
policy specifies Astra Max. Actual runtime model/effort and token/cost telemetry
are not exposed here. No model change or independent delivery review is claimed.
The live harness goal is null. CLI memory was not updated. This local dependency
does not close #509, #510 or the protected-object feature. The parent retains
issue status and integration ownership; publication and merge remain outside
this subthread.
