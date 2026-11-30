# Cross-cutting roadmap/backlog coverage audit — 2026-11-30

Read-only inventory against merged tree `53240e2e60` in `tmp/named-array-parameters-410`; issue evidence is the supplied 121-open-issue snapshot `tmp/open-issues-planning-audit-20261130.json`. No GitHub mutations, source edits, tests or proofs. This subthread excludes the exhaustive callable/package and array/String/loop/scalar-expression inventories owned by other auditors.

## Count to merge into the lead audit

**Two coherent delivery-residual clusters lack a dedicated open capability issue in this subthread: one umbrella-only and one with no issue.** If the owner literally means “no mention in any open issue,” the strict number is **one**, because #33 mentions local use. Splitting the initializer's literal-only default from its first/unique placement would produce three smaller candidate units, but two is the more useful count until motivating examples settle that split.

These two are candidates for explicit disposition and scope, not assertions that expansion is authorized or desirable:

| ID | Coherent residual | Evidence in current support/direction | Open issue coverage and classification |
| --- | --- | --- | --- |
| R1 | Local `use` declarations for already admitted runtime packages; associated context/name-visibility closure | `language.md:184–191` explicitly excludes local `use`, `use type`, renamings and other context forms because visibility is context-only. The narrower local-use interaction was explicitly requested as remaining roadmap work in `docs/reviews/review-e2c4fc2.md:418–434`; `catalogue/silver.json:96–108` and `:212–224` record `local_use_declarations: false`. | **Umbrella-only**: #33 I12 says “local use clauses are untracked.” No dedicated capability issue. #3 has “Names lexical-call adapter” in its title but its body owns deferred source-bridge proof refinements, not admission of local use. Do not count every unrelated context mechanism as an additional committed unit. |
| R2 | Broader placement/forms of the existing `First_Or_Default` input operation | `language.md:288–292` excludes further calls/placements; `:1672–1679` requires one first immutable String binding and literal default. `catalogue/silver.json:228–245` fixes `arguments: [string_literal]`, `count: 1` and first/unique immutable binding. `roadmap.md:1330–1334` explicitly calls broader API placement direction needing its own motivating scope/assurance; `:1461` again leaves it separate. | **No open capability issue**: no open body scopes “API placement” or “additional argument APIs.” #153 mentions `First_Or_Default` only as a fixed-library Why3-session entity; it does not scope placement expansion. Neither #11 nor the capacity work owns this residual. Keep first/unique/immutable placement and default-expression expansion together provisionally; split only if a concrete plan gives them independent outcomes. |

A third **unselected future capability**, broader argument APIs/count/indexed retrieval, is explicitly direction in `roadmap.md:1330–1334` and generated Stage 26 (`rosetta/progression.md:1750–1760`). It has no dedicated open issue, but is not another delivered-capability residual like R1/R2. Keep it in the future-direction count below. #93 is argument **byte/value capacity**, not argument API/count expansion.

## Cross-cutting items that are already specifically tracked

| Unit | Current rule/direction | Dedicated coverage |
| --- | --- | --- |
| Source-size, expression-leaf and operator budgets; literal exponent cap | `language.md:110–113`, `:372–387`, `:1414–1429`, `:1659–1663`; `roadmap.md:1032–1033` | #92 explicitly replaces the 4,096-byte source cap, removes 63 operators and 64 leaves, raises the exponent maximum to the pinned limit, and synchronizes catalogue/fixtures. Deferred, with later-instruction gating. |
| String/value/output/argument byte capacities and runtime contracts | `language.md:1781–1791`; `roadmap.md:1034–1037` | #93 expressly expands these domains under justified capacity rules and updates runtime/contracts/input tests. It does not remove the printable-ASCII repertoire or one-argument API. |
| Capacity/scaling machinery and assurance prerequisite | `roadmap.md:941–953`, `:1015–1040` | #88–#91, #94 and #119/children are scoped work packages, not hidden tasks. Preserve the leading 2026-10-24 deferred disposition; later paragraphs retain historical active wording. |
| Planned remaining Ravenscar foundations and integrated concurrent assurance | `roadmap.md:109–150` | #417 protected scalar state; #418 static tasks/persistent loops; #419 entries/barriers; #420 clock/delay; #421 profile/runtime/integrated assurance. #422 scopes Jorvik reassessment, including richer barriers/callers/relative delays. **No missing cross-cutting issue in this current queue.** |
| Source-bridge refinement, report/stack cleanup and dense-capacity rechecks | `docs/planning.md:176–188`; `roadmap.md:1320–1328` | #2/#3/#5 are actual conditional follow-ups. Their broad titles do not establish implementation coverage for new source syntax or API placements. |

## Deliberate current restrictions, not automatically work items

These are finite examples of the boundary, not extra additions to the two-unit residual count:

- ASCII source/comment/identifier/literal repertoire and excluded BOM/FF/VT/non-ASCII bytes: `language.md:114–128`, `:230–253`. The generated Unicode-identifier candidate exists at `rosetta/progression.md:2063–2069`, and #11 mentions it as unsupported future surface; this is not a missing promised Unicode implementation. Unicode text processing is separately unselected (#395 explicitly retains that boundary).
- Fixed Main entry shape, mandatory `SPARK_Mode` and no application exception handlers: `language.md:142–145`. Oracle `oracle.md:6` permits only the SPARK_Mode pragma; other author pragmas/contracts cannot be converted into backlog obligations without an applicable owner decision/Oracle amendment (`oracle.md:5–7,16`).
- Exact shell package sets and requirement for `Silver_IO` even if no call occurs: `language.md:155–162`; `catalogue/silver.json:1687` and `:1740`. Their stated purpose is runtime/report-policy selection. Loosening import-shell rules is a possible language choice, not an unfulfilled guarantee.
- Each declaration introduces one name and all admitted object declarations are initialized: `language.md:274–286`. General multi-name/uninitialized forms have no committed expansion plan; exclude them from the missing-ticket count rather than infer a goal to implement all Ada.
- Unlisted APIs/packages, direct `Ada.Text_IO`/libc access and environmental assumption relaxation: `language.md:1719–1720`; `oracle.md:17,20–21`. A listed package never admits all its operations. File/stdin/stderr APIs are future generated candidates, not current missing-library work.
- Binary attestations, dependency provenance, hostile-build defenses, compatibility machinery and additional proof systems: `roadmap.md:1524–1537`. These are expressly deferred direction with triggers, not a partially delivered language area. No need to create one issue for every listed possible defense/tool.

## Broad future direction: separate count, not 40 hidden delivery defects

The current render has 44 stages: baseline Stage 1 plus 43 future stage groups (`rosetta/progression.md:19–25`). Dedicated open stage issues cover Stage 2 (#11), Stage 3 (#12) and Stage 4 (#395). Thus **40 future generated stage groups have no dedicated open issue** (Stages 5–44). This is intentional under `docs/planning.md:201–209`: issue only the next few stages, not every future candidate. They are visible design questions and assessments, not 40 authorized, scoped implementation work packages.

Records (Stage 11, `rosetta/progression.md:714–724`) and enumerations (Stage 19, `:1370–1382`) are two such visible future areas. The roadmap says records, enumerations, generics, heap allocation and general while loops are not Ravenscar prerequisites (`roadmap.md:130–141`, `:1363–1370`); that statement does not promise their implementation. Networking and demanding real-world programs remain candidates (`:1370–1374`).

The forty groups, preserving the generated grouping, are:

- Stage 5: Boolean objects (`rosetta/progression.md:189`).
- Stage 6: integer division (`rosetta/progression.md:217`).
- Stage 7: while loops (`rosetta/progression.md:287`).
- Stage 8: functions (`rosetta/progression.md:407`).
- Stage 9: characters (`rosetta/progression.md:547`).
- Stage 10: string indexing (`rosetta/progression.md:604`).
- Stage 11: records (`rosetta/progression.md:716`).
- Stage 12: multidimensional arrays (`rosetta/progression.md:793`).
- Stage 13: case statements (`rosetta/progression.md:916`).
- Stage 14: floating point (`rosetta/progression.md:1034`).
- Stage 15: conditional expressions (`rosetta/progression.md:1055`).
- Stage 16: floating-point images (`rosetta/progression.md:1141`).
- Stage 17: unconstrained arrays (`rosetta/progression.md:1239`).
- Stage 18: text parsing (`rosetta/progression.md:1327`).
- Stage 19: enumerations (`rosetta/progression.md:1372`).
- Stage 20: standard input (`rosetta/progression.md:1443`).
- Stage 21: modular types (`rosetta/progression.md:1509`).
- Stage 22: file input (`rosetta/progression.md:1577`).
- Stage 23: exit status (`rosetta/progression.md:1616`).
- Stage 24: big numbers (`rosetta/progression.md:1658`).
- Stage 25: file output (`rosetta/progression.md:1715`).
- Stage 26: further arguments (`rosetta/progression.md:1752`).
- Stage 27: string ordering (`rosetta/progression.md:1791`).
- Stage 28: packages (`rosetta/progression.md:1826`).
- Stage 29: exponentiation (`rosetta/progression.md:1850`).
- Stage 30: generics (`rosetta/progression.md:1880`).
- Stage 31: block statements (`rosetta/progression.md:1901`).
- Stage 32: membership tests (`rosetta/progression.md:1924`).
- Stage 33: tagged types (`rosetta/progression.md:1947`).
- Stage 34: recursive procedures (`rosetta/progression.md:1965`).
- Stage 35: standard error (`rosetta/progression.md:1981`).
- Stage 36: access types (`rosetta/progression.md:1996`).
- Stage 37: fixed point (`rosetta/progression.md:2011`).
- Stage 38: integer object size clause (`rosetta/progression.md:2025`).
- Stage 39: static integer types (`rosetta/progression.md:2035`).
- Stage 40: Integer object Size attribute reads (`rosetta/progression.md:2045`).
- Stage 41: fixed string replacement (`rosetta/progression.md:2055`).
- Stage 42: unicode identifiers (`rosetta/progression.md:2065`).
- Stage 43: assignment target name (`rosetta/progression.md:2075`).
- Stage 44: variant records (`rosetta/progression.md:2085`).

This count overlaps the other auditors' broad areas (functions/arrays/String/loops/Boolean/etc.) and must **not** be added to a count of concrete residual units. It measures the candidate horizon only. Grouping full new language families differently would change a work-package estimate; nothing supports a finite exact count of all eventual Ada-like features.

## Stale umbrella evidence

- #11 still identifies the October 25 snapshot and lists three stage-2 tasks (Law of cosines, Return multiple values, Named parameters). Current `rosetta/progression.md:135–137` has one; the other two are delivered baseline forms. Its generic admission question asks for “procedures” but provides no current residual checklist, scoped follow-up ownership or expression-function-call coverage. #11 cannot safely serve as a catch-all claim that every narrow callable exclusion is tracked.
- #12 still lists 15 stage-3 tasks. Current `rosetta/progression.md:147–159` has 11; constant iteration, rotation, sums, named arrays and other narrow deliveries did not refresh its body into a usable residual work list. Its broad “which array types, aggregates and index forms” question is an umbrella, not individual follow-up scope.
- #395 is a useful contrast: its current leading delivery section preserves the precise supported identifier and explicitly keeps the broad stage open with 15 remaining assessed tasks and a list of exclusions/candidate boundaries. It still does not authorize its successors. Reuse this explicitness; do not treat every mentioned exclusion as a scoped increment.
- #33's “local use clauses are untracked” has survived as an unchecked informational item. That is evidence of acknowledged but undedicated residual coverage, not a new feature issue merely because the old review report requested a roadmap entry.

## Mechanism defect and smallest remedy

The existing policy has almost all the needed machinery but no definite owner for the residual list after a bounded capability closes:

1. `docs/planning.md:22` assigns work items/follow-ups to GitHub issues, while `:124–142` requires scope/boundaries and an issue for each **selected implementation increment**. Neither says what must happen to explicitly deferred interactions left outside those increments.
2. `docs/planning.md:201–216` requires near-term stage issues and explicit remaining forms/samples after partial admission, but broad unsupported identifiers and prose satisfy that wording. `:241–243` explicitly leaves direction as prose.
3. `roadmap.md:1388–1393` says each exclusion needs a concrete reason and an unimplemented interaction “stays open,” but does not say whether “open” requires a scoped issue or merely a sentence. Closing narrow implementation issues while leaving that sentence/umbrella intact therefore passes the routine without creating reviewable residual work.
4. `docs/planning.md:189–191` completion synchronizes support documents and closes the implementation issue, but has no residual-coverage check. Generated stage reconciliation can also leave #11/#12 bodies stale while updating just Stage fields.

Add one short completion checklist item to the existing delivery/capability-record routine: **for every finite residual interaction explicitly identified by this delivery, either link a scoped open issue (existing umbrella/subissue is acceptable only if its body actually names the residual, reason, next outcome and completion boundary), or record “deliberate limitation; no expansion planned” with the reason.** Keep unselected new families as roadmap/progression direction. File one Backlog issue per coherent future delivery unit only where follow-up intent exists; issue creation supplies no implementation authorization. Refresh affected broad stage bodies as part of the existing render/closeout step. This uses existing issues, capability records and the board; no new database/framework, all-Ada inventory or approval gate is needed.
