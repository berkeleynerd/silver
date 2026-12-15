# #418 independent report-policy review

On 2026-12-15 I reviewed `6544d3b1f66f38011d0fc0230006a05889f88520`
in `tmp/static-task-prefix-418` for #550 and draft PR #553. This follows
finding 2 of `followup-proof.md`. File references use that commit.
Selected reviewer settings were GPT-6.3 Astra, Max. Runtime confirmation,
elapsed time, token usage and cost were unavailable. I ran no build,
proof or test. ALI interpretation is under separate review. The new Lean
declarations still need validation.

**Verdict.** Keep #550 open for one source-correspondence gap. The
normalized policy resolves the warning counterexample and implements the
intended claim and reference conditions. I found no disagreement with
the current native decisions on the audited task domain. The machine
comparison still leaves several of those decisions outside its scope.

## High priority — shared task policy is copied through the source check

`proof/Silver/StaticTaskPolicySource.lean:25–95` reconstructs the witness
formula, part of the worker site check, the worker record selector and a
fragment of the exact-count loop. Every intervening region is taken from
the same live `applicationPolicyBody` by `StaticTaskPolicyPieces.lean:14–26`.
The kernel checks the join. It has no independent equation for the task
decisions inside those regions.

For example, consider a package with a warning only on action 1. Swapping
`then 1 else 2` to `then 2 else 1` in the three clean-owner tests in
`src/silver_library_reports.adb:2359,2517,3929` preserves all slice lengths.
This would change which action loses Effects in the string policy,
executable and raw policy together. All three lines are in copied regions
of `shared_exact`. The Lean tests of `clean flow 1` and `clean flow 2`
would remain unchanged. This is a hypothetical source edit, not an
observed producer failure.

The same gap covers the task owner mapping, assumption permissions,
per-target token insertion and completion, worker nonempty test, Effects
selection and the dispatch to these checks and the worker witnesses.
See `src/silver_library_reports.adb:1071–1079,1199–1209,2668–2724,
2822–2829,2880–2889,2919–2943,3322–3343`.
`StaticTaskPolicySource.lean:108–138,192–232` usefully binds the two
slot operands and the Complete table. Its `Required.First` and
`Required.Second` are still supplied by the unexamined shared policy.
`StaticTaskClaims.lean:65–75` decides a logical predicate over decoded
lists. The file proves its equivalence to the expected permutation,
without a comparison to the native seen-token updates.

**Repair.** Bind one side of the verified SPARK refinement, for example
the task branches of the string ghost policy above. Use shared operands
for the clean-owner selectors, owner and predicate mapping, permissions,
nonempty test, token updates, final sets and witness and dependency calls.
On decoded records, compare the per-target scan starting with empty sets
to `ReferenceChecks`, using freshness for `Nodup` and membership for the
final bits. Instantiate `native_direct` on active ordinals using
`Counts` and `TaskReports.Active.workers` from
`StaticTaskBound.lean:104–106,133–160`. Connect that interpretation to
`Projection.flags` through the existing equivalences. A focused check
should distinguish the two owner orders with exactly one warned action.
No general JSON parser proof is needed for this comparison.
See `oracle.md:9–13,27–29` and `docs/assurance.md:1390–1408,1449–1464`.

## Coverage and limits

* `StaticTaskClaims.lean:11–29,156–273` and
  `StaticTaskProjection.lean:43–48,70–96,139–147` remove the independent
  warning switch, reject Main flow and inactive owners, and derive
  the one- or two-worker domain from the inventory. The fourteen cells
  and freshness check preserve distinct workers on a shared action.
  `StaticTaskClaims.lean:77–154` requires empty nonworker premises and
  the correct nonempty worker sets in either order. A warned target
  still occurs in its callers' assumptions.
* `StaticTaskPolicy.lean:28–111` counts each declaration's ceiling and
  nontermination evidence separately. `language.md:2231–2236` now limits
  the Main-only rule to finite packages.
* `StaticTaskToolPipeline.lean:74–139` separates scalar coverage and
  legitimate elimination from structural duties. `StaticTaskDelivery.lean:26–108`
  uses the issued observation for the same job, generated work and proof
  step count and obtains each worker's duties and witness counts.
  The publication request is for the projected flags. The shared
  metadata, coverage, source sites, message, suppression, scalar and JSON
  checks at `src/silver_library_reports.adb:6934–6988` are separate.
  `src/silver_library_reports.ads:51–62,124–129` relates scanner and
  policies. It does not derive those responses for a particular file.
  This limitation and authentic issuance, normalization and successful
  observations are documented at `docs/assurance.md:352–359` and
  `docs/trusted-boundary.md:462–493`. The theorem gives no raw report
  acceptance or publication I/O result.
