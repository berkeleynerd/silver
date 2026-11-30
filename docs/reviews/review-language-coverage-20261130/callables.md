# Callables specialist review: G01–G25 (callable, subprogram, package and statement surface)

Path aliases used below (both absolute):
- `W` = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree`
- `I` = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs`

Everything here is static reading with Read/Glob/Grep. Nothing was executed, built or proved. Source examples and inferences from compiler source are statically reasoned and unexecuted.

## 1. Verdict and coverage

**Verdict:** all 25 rows describe forms that are excluded today, and none has dedicated actionable open coverage. The list is usable for triage after corrections, but "25 (14 no coverage / 11 umbrella)" is a grouping artefact, not a measurement.

- No row is rejected and none is fully tracked.
- Six rows bundle outcomes of very different cost.
- Five rows are not independent outcomes.
- One form the inventory parked as "broader" (B09, input-only procedures) is a hard prerequisite of two counted rows.
- At least four adjacent forms are missing from both the counted and the broader lists.
- I found no correctness mismatch affecting already-admitted programs in this scope. I did not search exhaustively.

**Coverage:** all of G01–G25 reviewed; no assigned ID unreviewed.

## 2. Findings on the inventory's claims

1. **Exclusions are real.** Each row matches current rules in `W/language.md`, `W/catalogue/silver.json` and pinned rejection tests (line references in section 3).
2. **The 14/11 split is not robust.** Only #395 (open) literally names a callable form in this scope: "String/array parameters" and "whether buffers may be passed to the existing scalar functions and procedures".
   - #11 never mentions functions, calls, returns, defaults, captures, effects or local declarations.
   - #12 never mentions subprograms or packages.
   - "Umbrella" status mostly tracks which generated stages happened to receive stage issues (Stages 2, 3, 4), not planning state. G01 maps equally well to generated Stage 8 "functions" (`W/rosetta/progression.md:405-413`) and G18–G23 to Stage 28 "packages" (`:1830`); neither has an issue.
   - Robust claim: 0 of 25 have a scoped increment.
3. **The near/far boundary is inconsistent.** The catalogue has one exclusion entry, "zero-formal or input-only procedures" (`W/catalogue/silver.json:1628`), and adjacent pinned rejections (`W/tests/test_scalar_procedures.py:36,39`). The inventory counts zero-formal (G05) as near and input-only (B09) as broader. A zero-formal procedure is necessarily input-only.
4. **Package routines already have what G02, G05 and G16 ask for.** Package routine frames bind formals and captured state before locals, and allow zero-formal and effect-free procedures (see N-CALLABLES-03 for line evidence). Main-local routines have array `in` formals that package routines lack. The rows read as greenfield features; they are largely parity gaps between two routine models.
5. **The report's "most surprising everyday omissions" list (`I/inventory/report.md:122-130`) omits procedures that print.** No routine other than Main can call `Put`/`Put_Line` (`W/language.md:681-683`, `:876`). I rank this second only to G01.
6. **Proportionality:** this scope supports roughly 10–11 coherent packages, of which 4–6 are near-term candidates. The rest need a one-line disposition (dependent, deliberate limit, research) in the existing capability records, not 25 tickets.

## 3. Disposition table

"Open-issue reality" reflects bodies I read; closed issues are history only.

| ID | Disposition | Rule verified (under `W/`) | Open-issue reality | Why |
| --- | --- | --- | --- | --- |
| G01 | keep; split by position class | `language.md:598-602, 565-570, 666, 838-840`; `catalogue/silver.json:1590-1600`; `tests/test_scalar_functions.py:98-113`; `tests/test_library_packages.py:337-351` | None. Closed #298 records the exclusion. #11 does not name functions. | Highest everyday value. Statement-level positions appear to share one rule (call atom with declared result interval; actuals in incoming state). Declaration initializers conflict with exact-value elaboration (`language.md:341-351`) and belong with G02/G16; package initializers belong with G19. |
| G02 | merge (routine-frame parity with G05, G16a, N-01) | `language.md:549-558, 683`; `tests/test_scalar_functions.py:207-217` | None | Residual is Main-local only; package routines already do this (finding 4, N-03). |
| G03 | keep; split function / procedure | `language.md:565-570, 681-683`; `tests/test_scalar_functions.py:75-84`; `references/spark/16.1/docs/lrm/source/subprograms.rst:2074-2077` | None | Function half: allow nested returns while keeping the mandatory terminal return, avoiding return-coverage analysis. Procedure half does not depend on G15 while the leading `out` prefix stands. Shares join machinery with peer G52. |
| G04 | deliberate-limit decision | `language.md:537, 648, 817-819, 905`; `tests/test_scalar_functions.py:64` | None. Closed #392 excluded it; `docs/named-scalar-arguments.md:35-38` calls defaults optional for the driver. | Valid Ada, no driver, trivial workaround. Record a disposition rather than a backlog item. |
| G05 | merge | `language.md:537-544, 648-649, 820-821`; `catalogue/silver.json:1560, 1628`; `tests/test_scalar_functions.py:57` | None | Function half is a named constant under the closed frame. Procedure half needs B09 removed and is useless without G24, G16b or G17. |
| G06 | keep (one increment) | `language.md:527, 544-547, 302-306`; `tests/test_scalar_functions.py:60-61`; `references/ada/2022/RM-6-1.html:96, 110-114, 221-222` | None | High surprise, trivial workaround. Not parser-only: minimum formal spelling falls from 7 bytes to 4 (2 per grouped name), so the pooled 4096/7 capacity argument must be re-derived, or wait for #89/#92. |
| G07 | deliberate-limit decision | `language.md:555-556, 578-581, 689-692`; `tests/test_scalar_functions.py:213` | #11 names "subtype declarations" generically | Earlier Main-level subtypes are already visible in bodies. Low value. |
| G08 | merge into G10 and G24 | `language.md:549-563, 681-683`; `tests/test_scalar_functions.py:224-226` | Effectively none: #395 names String parameters, not routine-local objects | No user-visible value alone (closed frame has no String inputs, results or output). The real need is N-07. |
| G09 | keep (dependent) | `language.md:555-556, 652-656, 1114-1115`; `tests/test_scalar_functions.py:227-228` | #12 does not mention subprograms; closed #410 excluded it | Practical use depends on G02 (aggregates reading formals) and peer G42 (`others`). |
| G10 | split | `language.md:529, 541, 652-653, 947-954` | #395 genuinely names String parameters; nothing for Character or results | Character formals/results: scalar-like, keep. String: broader research. The formal subtype is undecided (N-06). Unconstrained String results carry no length facts to callers under modular, contract-free proof. |
| G11 | split | `language.md:652-654, 1096-1097, 1114-1115`; `references/spark/16.1/docs/ug/en/source/language_restrictions.rst:248-272, 345-353`; `.../specification_features.rst:1087-1095` | #12 nominal; #395 lists array parameters as an exclusion | `in out` named-array formals: keep, high value (in-place sort/fill); no caller facts to invalidate since no per-cell facts exist (`language.md:1082-1088`). `out` formals: cell-by-cell initialization draws flow false alarms; needs whole-array assignment (peer G44) or stays a limit. `Relaxed_Initialization` is an author aspect. |
| G12 | broader research (dependent) | `language.md:541, 1110-1115` | #12 nominal | Not independently deliverable: needs a way to build the result (G09 or aggregate return) and to consume it (peer G44). |
| G13 | keep (small) | `language.md:603-608, 703-705` | #12 mentions aggregates only for declarations | In practice aggregate actuals only. Callee facts ignore actual values, so no storage question. |
| G14 | split | `language.md:706-711`; `tests/test_scalar_procedures.py:160-167`; `references/spark/16.1/docs/lrm/source/subprograms.rst:1985-1998`; `.../declarations-and-types.rst:553-556, 577-581` | #11/#12 nominal | Single component: keep, low. Two components of one array (`Swap (A (I), A (J))`): SPARK aliasing depends on run-time index values; interval analysis cannot show `I /= J` for common idioms. Broader research; G11 `in out` serves the swap use case. |
| G15 | keep (low-medium) | `language.md:658-677, 844-847`; `tests/test_scalar_procedures.py:54-76` | #11 "parameter modes" only | Workaround is a dummy leading assignment. A structural all-paths rule is decidable. |
| G16 | split by constant / mutable | `language.md:552, 572-574, 869-873`; `docs/bounded-library-packages.md:69-76`; `tests/test_library_packages.py:366-370` | None | (a) Earlier immutable constants, Main-level and exported: one constant-freezing mechanism, high value; merge with G02/G05. (b) Mutable outer reads/writes: effect and alias sets; plan with G17. |
| G17 | keep (mid) | `language.md:869-872`; `tests/test_library_packages.py:359-365` | None. #419 says "retain complete caller analysis through #416 package calls". | Adds indirect call chains that Ravenscar caller analysis must cover; sequence deliberately. |
| G18 | keep (near) | `language.md:823-830`; `tests/test_library_packages.py:264`; `src/silver_output_profile.adb:9449-9454` | None | Same checking as an exported routine minus spec matching. Bundle N-04. |
| G19 | deliberate-limit decision | `language.md:805-809`; `tests/test_library_packages.py:389`; `references/spark/16.1/docs/lrm/source/packages.rst:9-14, 2324-2332` | None | Little value with static scalar state; useful only once G22 exists. Elaboration may write only the package's own state. Interacts with #418 activation after elaboration. |
| G20 | broader research (dependent) | `language.md:738-743, 784-800, 876-878`; `tests/test_library_packages.py:429`; `references/spark/16.1/docs/lrm/source/packages.rst:2299-2316, 2610-2626` | No issue. `docs/ravenscar-tasking-plan.md:130-134` lists unit count and dependency depth as pending; `roadmap.md:127-131` says a general library system is not implied. | All units share 4,096 bytes (#92). "Known to precede" is available without author pragmas only for body-less units. |
| G21 | merge with G20 as first increment | `language.md:811-814`; `src/silver_output_profile.adb:8679-8684`; `tests/test_library_packages.py:127-132`; `references/ada/2022/RM-7-2.html:61-70`; `.../packages.rst:2308-2309` | None | Simplest package form, but low standalone value under the one-package limit. Natural SPARK-legal base for a multi-unit topology. |
| G22 | split | `language.md:786-800, 817-819, 876`; `tests/test_library_packages.py:433` | Effectively none: #12 does not mention packages | Private array state: keep, near-mid (the Queue sample uses two scalar cells, `samples/rosetta_queue_definition/queue.adb:3-5`). Exported array types and array formals in package signatures: the #410 capability across the unit boundary. |
| G23 | split (dependent) | `language.md:789-800, 876` | None | Exported constants: cheap. State: needs String operations in routine bodies. Interfaces: G10 across the unit boundary. |
| G24 | keep; split | `language.md:572-574, 681-683, 876`; `src/silver_io.ads:18-36`; `src/silver_arguments.ads:9-22`; `references/spark/16.1/docs/lrm/source/subprograms.rst:104-111, 137` | No issue. #421 criterion "safe output ownership" and `docs/ravenscar-tasking-plan.md:111-114` make output outside Main a pending decision for tasks. #11's one remaining sample sketches a printing helper (`rosetta/l/law-of-cosines-triples/silver.md:9`). | Procedures only (SPARK functions have no outputs and must return; `Put` is `Always_Terminates => False`). Needs N-01 and N-07. Split: output (may-effect), validity query (pure, `Global => null`), Reject (must-effect), package I/O (needs context clauses on package units). |
| G25 | merge with peer G39/G40 | `language.md:528, 540-541, 1035-1037, 1127, 1163`; `docs/named-array-parameters.md:31, 99` | #12 nominal; closed #410 deferred it | Valid and correctly rescued. Ada formals need a named type, so G39 is a prerequisite. |

Primary dispositions: keep 9 (G01, G03, G06, G09, G13, G15, G17, G18, G24); merge 5 (G02, G05, G08, G21, G25); split 6 (G10, G11, G14, G16, G22, G23); deliberate-limit decision 3 (G04, G07, G19); broader research 2 (G12, G20).

## 4. Specific checks requested

- **C16 + C17 under G16:** defensible for counting, wrong axis for planning. The record's stated need (constant freezing and slot mapping) serves Main-level and exported constants alike, and does not serve mutable capture, which needs effect sets and alias rules. Split by constant versus mutable.
- **Local versus package String and array rows:** outcomes are only partly independent.
  - Independent: G09, G11 `in out`, G13, G22 private state, G23 constants.
  - Not independent: G08, G12, G25, and the "interfaces" parts of G22/G23, which are G10/G11/#410 repeated across the unit boundary.
  - Because Main-local and package routines use separate signature machinery, every interface form is implicitly a double delivery. "Writable array formals in package routines" belongs to neither G11 nor G22 as written.
- **#11/#12/#395:** only #395 covers anything by name (String/array parameters). #11 and #12 are stale generated-stage records.
- **G25:** valid, but half of one capability; by the #410 precedent it should be planned with G39/G40. Two more ownership-split leaks of the same kind exist: unconstrained formals (N-06) and bounds queries on Boolean-array formals (owned by neither G25 nor G40).

## 5. Enrichment candidates

| ID | Candidate | Evidence | Example impact (statically reasoned, unexecuted) | Existing ticket | Dependencies | Confidence |
| --- | --- | --- | --- | --- | --- | --- |
| N-CALLABLES-01 | Input-only Main-local procedures (inventory B09) belong in the near set | `W/catalogue/silver.json:1628`; `W/language.md:648-649`; `W/tests/test_scalar_procedures.py:36, 39`; `I/inventory/callables.md` row B09 | `procedure Show (N : in Integer)` is rejected before its body is read | None | Prerequisite of G24 and G05's procedure half | High |
| N-CALLABLES-02 | Expression functions | Rejection pinned at `W/tests/test_scalar_functions.py:70`; absent from the exclusion sentence (`W/language.md:542-544`), the catalogue list (`:1559-1571`) and both inventory lists. GNATprove derives an implicit postcondition without author contracts (`W/references/spark/16.1/docs/ug/en/source/specification_features.rst:1514-1530`). | `function Is_Even (N : in Integer) return Boolean is ((N mod 2) = 0);` | None | Equivalent to a zero-statement body with terminal return; pairs with G01 | High that it is unlisted; medium on priority |
| N-CALLABLES-03 | Routine-model asymmetry: plan G02, G05, G16a and N-01 as parity work | `W/language.md:834-835`; `W/catalogue/silver.json:35`; `W/src/silver_output_profile.adb:9231-9278, 9309-9326` (locals parsed in a frame that already holds formals), `:8321` (exactness required only for non-local objects); `W/tests/test_library_packages.py:292-297, 131-132`. The captured-state case is test-pinned; the formal-read case rests on spec text and code structure. | `R : Integer := N;` is admitted in a package routine and rejected in a Main-local one | None | Unification cost not assessed | High on asymmetry; low on cost |
| N-CALLABLES-04 | Package-body private constants and subtypes | Constants rejected at `W/src/silver_output_profile.adb:9439`; no subtype branch in `:9430-9448`; grammar at `W/language.md:794-797`; not named in the exclusion list at `:876-879` | A queue capacity constant must be exported or duplicated as a literal | None | Bundle with G18 | High (static) |
| N-CALLABLES-05 | Specification-level mutable variables | Rejected at `W/src/silver_output_profile.adb:8654`; not named at `W/language.md:876-879`; SPARK requires `Elaborate_Body` when spec state is also assigned in the body (`W/references/spark/16.1/docs/lrm/source/packages.rst:2629-2636`) | `Counter : Integer := 0;` in a spec | None | Probably a deliberate limit; needs a recorded reason | High that it is unlisted; low priority |
| N-CALLABLES-06 | Unconstrained formals (String and unconstrained arrays) have no row | `I/inventory/values.md:60, 94` delegate them to the callable audit; `I/inventory/callables.md` has no such row. No constrained String subtype or String bounds attribute exists in `W/language.md`, and indexing needs bounds known at elaboration (`:947-954`). | `procedure Print (S : in String)` cannot index `S` under current rules | #395 (question only) | Blocks any scoping of G10 String and G23 interfaces | High on omission |
| N-CALLABLES-07 | String expressions and Character/String predicates in routine bodies without String locals | `W/language.md:562-563, 679-683`; G08's title ties this to "local objects" | Output argument `"N =" & Integer'Image (N)` inside a procedure | None | Required by G24 output and G10 Character | Medium-high |
| N-CALLABLES-08 | Rejection explanations for excluded but Ada-legal forms | `W/README.md:482-484` (one fixed message, no location or rule); #4 defers "a nonmembership explanation channel until their diagnostic value warrants" | `if Is_Prime (N) then` yields only "Rejected: source is outside the Silver catalogue." | #4 (open follow-up) | Non-language; an advisory explainer outside the proved checker may suffice | High on evidence; medium on fit |
| N-CALLABLES-09 | Two adjacent compositions parked as broader: functions calling procedures (B10), and package completion order tied to spec order (B03, package half) | `W/language.md:685-687, 841-842, 823-825`; `W/tests/test_library_packages.py:324-335, 269-270` | Spec declaration order is forced by the implementation call graph | None | Same class as G17/G18; need at least explicit dispositions | Medium |
| N-CALLABLES-10 | Cross-scope note (peer-owned, not my assignment): String `'Length` as a scalar atom or loop bound, String `'First/'Last/'Range`, Integer subtype `'First/'Last/'Range`, and subtype-mark loop ranges appear in no G26–G54 title or `I/inventory/values.md` list | `W/language.md:319-320, 353-354, 360-362, 1572-1580`; `W/samples/rosetta_reverse_a_string.adb:8-11` hard-codes 3 and 7 | `for I in 1 .. Text'Length loop` is rejected | None found | Input to N-06 | Medium |

Illustrations (statically reasoned, unexecuted):

```ada
--  G01: rejected today. The admitted shape is "Prime := Is_Prime (N); if Prime then"
--  (W/samples/rosetta_primality_by_trial_division.adb:23-26).
if Is_Prime (N) then Silver_IO.Put_Line (Integer'Image (N)); end if;

--  G24 + N-CALLABLES-01: rejected twice (no writable formal; output in a procedure body).
procedure Show (N : in Integer) is
begin
   Silver_IO.Put_Line (Integer'Image (N));
end Show;

--  G03: rejected; today a flag variable and full iteration are required.
for D in 2 .. (N / 2) loop
   if (N mod D) = 0 then return False; end if;
end loop;
return True;
```

## 6. Proposed work packages and priorities

Candidates only. The Ravenscar queue (#417–#421, then #422) remains the owner-selected order; nothing here is authorized.

| Package | Covers | Named exclusions needing their own disposition |
| --- | --- | --- |
| A. Calls as expression operands | G01 statement-level positions, tiered: (1) Boolean call as a condition primary; (2) Integer call as a complete relation operand, Image/output argument, array-cell RHS, return expression, `out`-prefix RHS or single-depth actual; (3) general atoms in arithmetic, subscripts and bounds. Optional rider: N-02. | Declaration initializers (to C); package initializers (G19) |
| B. Return flow | G03 function nested returns, then procedure `return;`. Coordinate with peer G52. | Return-coverage analysis without a terminal return |
| C. Routine-frame parity | G02, G05 function half, G16a, N-01, N-03 | G16b mutable capture (to H) |
| D. Effects in procedures | G24 output first (static shell first), with N-01 and N-07; then validity query; Reject; package I/O | Effectful functions (inherited SPARK rule) |
| E. Signature conveniences | G06; G04 as a recorded limit | Inline formal ranges (Ada syntax, not a feature) |
| F. Array interfaces | G11 `in out`; G13; G25 + peer G39/G40; G14 single component | G11 `out`; G12; G14 component pairs |
| G. Routine-local values | G09; G07 as a recorded limit | G08 (to I) |
| H. Package/Main composition | G17; G16b | — |
| I. Text across callables | G10 Character; then G10 String after N-06; G08; G23 constants, state, interfaces | Unconstrained String results |
| J. Package body privacy and storage | G18 + N-04 (+ B03 package half); G22 private array state; G22 exported arrays | G19; N-05 |
| K. Unit topology | G21, then G20 as a star of independent packages before any package-to-package `with` | Elaboration-time cross-unit dependencies |

Top priorities by everyday composability (my judgement from static reading; costs unmeasured):

1. Package A, tiers 1–2.
2. Package D, output only, with N-01.
3. Package B, function half.
4. Package C.
5. Package F, G11 `in out`.
6. Package J, G18 + N-04.

Sequencing observations for the owner, not recommendations to reorder:

- #420's Time/Time_Span arithmetic and #417's protected functions will meet the same "call or operator inside an expression" question as G01.
- #421's output-ownership decision overlaps G24.
- G17 enlarges the call chains #419 must analyse.

Planning mechanics, keeping proportion: at most about six Backlog issues at package level, each naming its included IDs and exclusions. The remaining rows get one-line dispositions in the existing capability records, plus a refresh of the stale #11/#12 bodies. No new framework.

## 7. Record-accuracy notes (not capability gaps, not behaviour defects)

- `W/language.md:542-544` and `:651-656` present "inline range constraints" in formals and results as Silver scope restrictions that are "not Ada rules". Ada requires a `subtype_mark` there (`W/references/ada/2022/RM-6-1.html:83-96`). I confirm the inventory's note; this is a wording fix.
- The exclusions in N-02, N-04 and N-05 are enforced and (for N-02) test-pinned but not named with a purpose in the spec's exclusion lists.
- No spec/catalogue/implementation disagreement found for G01–G25. Lean artefacts were not inspected.

## 8. Questions and uncertainties

1. **Assurance style for effects in procedures (blocks G24 scope; informs #421).** Either every body guards itself over its full domain including invalid-input state, or the checker derives may-output / must-reject summaries and enforces path rules at call sites.
2. **Does G01 include declaration initializers?** Options: interval-valued declaration snapshots, admission-time evaluation, or an explicit exclusion. Blocks the G01 scope statement only.
3. **String formal typing (blocks G10 String, G23 interfaces).** Options: unconstrained `String` formals plus bounds attributes, named constrained String subtypes, or an explicit no-plan disposition.
4. **G06 timing:** re-derive pooled capacity now, or wait for #89/#92.
5. **Should B09 be counted with G05?** I say yes.
6. **Is package A, D or J wanted before #417–#420 design freezes?** Owner decision.
7. **Is G20/G21 worth planning while all units share 4,096 bytes?**

Uncertain inferences:

- Costs are unassessed throughout.
- The formal-read case of N-03 is not test-pinned.
- Whether GNATprove's flow heuristic accepts some loop-initialized `out` arrays was not probed.
- The Ada rule that default expressions are evaluated per call is from memory, not re-read in the pinned copy.

## 9. Coverage limitations and evidence provenance

**Read in full:**
- `I/prompts/callables.md`; `I/inventory/report.md`, `residual-items.json`, `callables.md`, `values.md`, `roadmap.md`; `I/issue-index.md`.
- `W/oracle.md`, `W/AGENTS.md`, `W/language.md` (1–1958), `W/roadmap.md`, `W/docs/planning.md`, `W/docs/ravenscar-tasking-plan.md`.
- `W/tests/test_library_packages.py`, `W/src/silver_io.ads`, `W/src/silver_arguments.ads`.
- Open issue bodies #2, #3, #4, #6, #11, #12, #33, #92, #395, #398, #417–#422; closed #298, #370, #392, #410, #416, #425.

**Read in part:**
- `W/development.md` 1–145.
- Capability records: scalar-functions 1–150, scalar-procedures 1–290, bounded-library-packages 1–170, named-array-parameters 1–160, named-scalar-arguments 1–90.
- `W/docs/assurance.md` 60–199; `W/docs/session-memory.md` 1–120; `W/README.md` 474–525.
- Catalogue entries for the five callable constructs.
- `W/tests/test_scalar_functions.py` 1–260; `W/tests/test_scalar_procedures.py` 20–199.
- `W/src/silver_output_profile.adb` 6940–7069, 8268–8342, 8600–8687, 9225–9454.
- `W/rosetta/progression.md` 1–190, 400–429; the Ada and SPARK reference lines cited above.

**Not read:**
- The other open issues (mostly "Unbounded programs" findings, plus tooling and performance). I relied on `I/issue-index.md` titles and three keyword searches across `I/issues`, which found callable-form terms only in #395 and closed delivery issues.
- Closed #260, #264, #286, #291, #297, #400.
- Lean sources, evidence packets, `rosetta/coverage.json`.
- Other role prompts and any peer output.

**Cited but not inspected:** Lean theorem names, proof and regression totals, and Rosetta candidate counts quoted from project records.

**Peer-owned rows** (G26–G54) were consulted only for dependencies. N-CALLABLES-10 needs the values specialist's confirmation.

**Model and effort** are as assigned by the launcher (Claude Fable 5.2, Max). I cannot verify runtime settings and report no cost, token or elapsed data.
