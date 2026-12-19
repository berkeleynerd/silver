# Scalar worker review follow-up

I compared `3e896f033a0bc0d80877fb7cdcc76867c0a14a32` with the original
review target `020b54e3c16cd554b73b3703290a2193de98aced`. **All four
original findings are addressed. One evidence reference needs correction
at the new target.** Both scope caveats are now explicit assumptions.

## Remaining correction

`docs/evidence/scalar-worker-runtime-616-20261218/records.json` line 4
still identifies the prior `docs/evidence/scalar-workers-619-20261218/records.json`
by SHA-256. I independently calculated both values.

| Index | SHA-256 |
| --- | --- |
| Original review target and runtime reference | `f46f646181703bc64e1c9b5752474c29ad96205d9a8d76da1e9e66290c4529c1` |
| Follow-up target | `530b254d73fdc672727676e30710abd8972322d393ef94e738d5c9a21d8178f0` |

Refresh the current cross-reference and identify the original digest as
historical, or identify the immutable historical file and document the
current link separately. All three input and report mappings are identical.
I decompressed and checked all 52 distinct payloads against their digests.
Both runtime inventories still match the eleven original inputs per order.
Only the two audit breakdown counters in each case changed. This finding
does not call for regenerating proof or build observations.

## Disposition of the earlier findings

1. **Escaped names resolved.** I compared the Python set at
   `scripts/check_evidence.py` lines 1504–1514 to all literals installed
   by the archived `why-keywords.adb` and `gnat2why-util.adb`. Both sets
   contain the same 83 names. The common set covers the checked program
   calls and both worker locals. Expanded modules and filenames keep their
   source-derived names. The saved `why-result` workspace has a worker-local
   short name `result__` in module `Protected_example__workerTK__result`.
   The new comparison handles this case.
2. **Input advisories resolved.** The saved `why-flow` report has exactly
   two `UNUSED_INITIAL_VALUE` warnings, for Player at specification line 6
   column 24 and Command at line 12 column 21. SARIF retains both as open
   warnings there. The two ineffective local initializers are distinct
   body warnings. Lines 1784–1794 check either input advisory against
   the exact source spelling and declaration site for the publisher or
   function. This excludes the entry output and other owners. The
   `unused` fixture covers the separate `UNUSED_VARIABLE` form. The
   modified tests include both positive variants and mutations.
3. **Breakdown resolved.** Lines 2106–2107 count the validated application
   witnesses by rule. Each original package has one function termination
   and three successful initialization records, each Main has zero.
   The corrected summaries assert 1 and 3 while retaining 23 flow and
   52 proof checks overall. The original reports are unchanged.
4. **Capacity resolved under the documented producer assumptions.** I
   recalculated the terms in `docs/evidence/scalar-workers-619-20261218/capacity.md`
   against the inherited protected-object and static-task allowances.
   The three actions, ordinary function, package, singleton, two workers
   and Main give nine scopes. Four flow records for each of eight objects
   per scope overcount the extra task locals and formals conservatively.
   The inherited scalar and statement terms still cover initialized
   locals, body diagnostics and initializer sites. Four written calls
   and four declaration checks fit the new charges. The package has
   eight AoRTE claims, the feeder Effects claim, two conditional action
   Effects claims and nine dependency tokens. Main has one Effects claim
   and no dependencies. Both original orders and the Result variant have
   three package Effects claims. Both input-warning variants have two.
   All five cases have nine package dependency tokens.

   The six terms sum to **88,866,543 bytes** per application report.
   This leaves **179,568,913 bytes** in the native application buffer.
   Including four support allowances gives **178,781,662 bytes** over
   all six projections. The production table sums to 102,004 raw and
   71,179 projected bytes per order. I checked that table's arithmetic
   only. These are projected storage bounds under the pinned schemas.
   Raw files, proof trees, execution stacks and prover resources have
   separate premises.

## Scope, ALI paths and review limits

The 4,096-byte shared source and the repeated name counts imply the
stated 992-byte bounds for package plus object plus operation and package
plus function, and 1,322 for package plus worker. Separators and suffixes
fit the 4,112-byte word. The 64-byte maximum physical stem and indexed
suffixes give 92 bytes beyond the workspace for the longest phase-one ALI
and 87 for the package report. With the cited standard layout's 3,189-byte
workspace bound both fit 4,096. The native reader checks the derived stem
and all four paths. For the three retained cases and both saved probe
workspaces each phase pair matches byte for byte. The observed globals
field counts are 56 for the package, 39 for Main and entry, 40 for the
other routines, 37 for the feeder and 38 for the computing worker.
The 57th slot detects overflow and the two tail words bring the line
payload to 242,608 bytes before metadata. I checked the stated list
selector ranges against `src/silver_library_reports.adb` lines 2093–2117.

The revised `docs/trusted-boundary.md` scalar section acknowledges both
limitations. The graph check ignores scope rows and cannot authenticate a
body by matching both phase copies and the shared specification checksum.
It relies on the current original producer invocation and stable paths.
The Why comparison relies on receiver, control-flow and formula translation
around the selected call operands and labels. The new text keeps those
premises separate from structural checks. No further scope change is
needed for the stated claims.

This is an independent source and artifact inspection on Linux x86-64,
with shell commands and descendants pinned to guest CPU 6. The assigned
review tier was GPT-6.3 Astra Max. Runtime model and usage telemetry were
unavailable for independent confirmation. Both saved probe wrappers exited
zero after reproducing the original audit failures. Their source snapshots
match the supplied probe units. I read their logs and retained workspaces
and ran no managed command, test, compiler, proof or application. The
lead's reruns and integrated review are separate evidence. The owner
retains the merge decision.

The inspection ran from 00:47:44 to 00:50:25 UTC on 2026-12-19 (161 seconds).
