# Follow-up on #418 proof and source correspondence

I reviewed commit `647cfc3719b4cccc6932daecc9ff5356975a8277`
in `tmp/static-task-prefix-418` on 2026-12-15 against the four findings in
`independent-proof-review.md`. References below are relative to that candidate.
The scope covers #548 and #550 in draft PR #553. This was a source review.
I ran no builds, Lean checks, native proofs or tests. New Lean declarations
still need validation. I changed only this report. The worktree was clean
at the start. A later edit to `StaticTaskClaims.lean` is outside this review.

**Disposition.** The source addresses findings 2 and 3. The two concrete
header defects in finding 1 and the inventory and width concerns in finding
4 are addressed. Keep #550 open for the reader and report comparisons below.
I found no new native rejection of genuine GNAT output or safety
counterexample. The gaps concern what the claimed proof establishes.

## Remaining findings

1. **High. The task ALI proof still bypasses the native parser.**
   `proof/Silver/StaticTaskGraphSource.lean:144–145,163–195` calls
   `Graph.read` directly. After reducing the file selectors and stem,
   `calls` closes by reflexivity. `StaticTaskAli.lean:100–112,253–293`
   proves success of the lexical, header and graph model on decorated
   producer files. The new `fields_exact`, `saturated_count` and
   `covered_flags` in `StaticTaskGraphSource.lean:35–68,204–242` give useful
   local comparisons. The parser in `Program.render` still has no
   corresponding byte or section execution connecting them to `Call.invoke`.
   In particular, changing the literal code that advances the section,
   resets the dependency flag or finishes a partial line, along with the
   source pin, could leave the proof unchanged.

   Follow the supported-file scope of #417 in `docs/protected-objects.md:422`
   and `proof/Silver/ProtectedAliNative.lean:93–150`. Give the task
   `Append` and `Read_Unit` loop and row transitions an interpretation paired
   with their rendering. Prove the line invariant on `Ali.Layout.fields`
   using `Separated` and `Lines`, including quoted absolute dependencies,
   LF and EOF, saturation at six fields and the five stored words. Use
   `Decorated` induction for the header and graph transitions and the
   existing field and census lemmas for active records. Call that reader
   from the route and use its equality with `Graph.read` on `Graph.Printed`.
   This needs no general rejection theorem for every damaged file.

2. **High. The normalized evidence still leaves Silver's flow and
   reference decisions unconnected to the native checks.**
   In `proof/Silver/StaticTaskClaims.lean:11–25`, a diagnostic has an
   arbitrary `warning` flag. For a one-action package, start with a clean
   report containing that action's Effects claim. Set the flow list to
   `[⟨.action 1, false⟩]`. This leaves `clean flow 1` true and all
   `StaticTaskProjection.lean:66–77` premises intact. The actual
   clean scan at `src/silver_library_reports.adb:2514–2518,2891–2906`
   tests just the resolved owner and would withhold Effects. The common
   diagnostic audit also rejects invalid provenance. The example exposes
   the unencoded domain of the projected argument. I have no evidence
   the producer emits this record.

   `StaticTaskClaims.lean:30–55` handles top-level duplicate detection.
   But `references` tests the desired permutation itself and
   `dependencies` decides the desired universal census with classical
   decidability at lines 57–85. `Printed.census` and `Printed.edges`
   already supply these same predicates. The native consumer instead
   checks active slots, nonempty worker assumptions, permission, duplicate
   tokens and the final predicate set per target. See
   `src/silver_static_task_reports.ads` and
   `src/silver_library_reports.adb:1202–1209,2688–2693,2747–2759,2845–2850,2985–3004`.
   `StaticTaskPolicySource.lean:87–111,144–192` pins text and proves the
   two slot numbers. It supplies no comparison of those checks to the
   permutation and census.

   A small repair is to project only audited flow owners with active
   action ordinals, no Main flow and no independent severity switch.
   Interpret the seven-by-two claim table and the restricted per-target
   predicate scan, including the nonempty-worker test. Prove equality
   with `required` and the permutation condition for the positive
   one- or two-worker domain using `Inventory.bound` and `target_slots`.
   Use the interpreted checks in `Projection.flags`. State that the
   resulting publication request concerns the projection. The shared
   metadata, coverage, scalar, location, message and JSON checks at
   `src/silver_library_reports.adb:6934–6988` remain separate. A claim
   about passing the entire native gate would need their response for
   the same observed reports. The raw/string SPARK refinement alone does
   not derive that response. See `docs/assurance.md:256–265` for #417.

3. **Medium. The ALI assessment omits path guards.**
   `src/silver_static_task_evidence.adb:341–360` validates the report
   directory, four paths and the stem length and recomputes the stem
   from `Spelling`. `StaticTaskProjection.lean:51–61,93–108` supplies
   only the inventory guard and successful lookups. A lookup has no
   relation to `Silver_Platform.Valid_Path`. The stem comparison in
   `StaticTaskGraphSource.lean:169` repeats the driver's definition.
   Carry installation path validity separately from I/O as in
   `ProtectedAssessmentProgram.lean:29–40,86–92` and apply these guards
   in the assessment. Derive the 1–64 stem bound and recomputation
   using `completeMetadata_valid`, `Graph.library_spelling` in
   `StaticTaskWidths.lean:41–48` and `Driver.stem`.

## Resolved items and scope

* `StaticTaskAli.lean:42–91,128–170` rejects every premature GG and
  single-field D. Both mutations occur in
  `tests/test_static_task_evidence.py:165–177` and
  `tests/test_static_task_audit.py:332–350`.
* `StaticTaskPhysicalCalls.lean:20–45,63–72,90–138` and
  `StaticTaskPhysicalUnit.lean:64–119,140–159` compare the direct calls
  on their reached frames, including rejected results, without successful
  finite-package parsing. `StaticTaskPhysical.lean:17–99,130–156` compares
  the preceding physical analysis and both fallback outcomes. Finite
  decline is the checked branch condition. Physical worker equations,
  contracts, storage and unit interpretation remain parameters as in #417.
* `StaticTaskDelivery.lean:23–84,91–108` extracts the job, output and
  proof steps from the same execution and uses the issued observation
  and library list in the publication trace. Its report lookups use
  the selected paths and inputs. Authentic issuance, tool completion,
  legitimate elimination, stable observations, compilation preservation
  and runtime exclusion and resources remain external.
* `StaticTaskBoundSource.lean:66–85,128–169`,
  `StaticTaskBound.lean:241–271` and
  `StaticTaskProjection.lean:113–142` derive the inventory, both report
  guards and bounded graph names on the actual source, including the
  shared target. `StaticTaskPolicy.lean:40–111` counts each worker pair.

**Documentation.** Qualify the Main-only ceiling rule at
`language.md:2231–2232` to the finite form. The task package covers
each worker and requires a ceiling and nontermination pair at each
declaration, consistent with `language.md:1243–1245`.
