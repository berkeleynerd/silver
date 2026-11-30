SILVER_PLANNING_REVIEW_COMPLETE

# Silver planning inventory: consolidated independent review

Target: merged main `53240e2e603a7b096eab471e6c49a6043cc3aee9`, the 54-row inventory and the 121-issue snapshot. This was read-only: nothing was executed, built, proved, filed or changed. Every source example and feasibility judgement is statically reasoned and unexecuted. #442 postdates the snapshot and was not reviewed.

## 1. Verdict

The inventory's rows are accurate, but its numbers are not a sound basis for decisions.

- **Row accuracy holds.** All 54 rows describe forms that current `language.md` excludes and Ada permits. No row has an open issue with scope and completion criteria. Expression-level calls (G01) are untracked.
- **"54" is one grouping among many.** At least 18 rows bundle separable outcomes. Two families of four rows are each a single capability. At least nine adjacent everyday forms have no row.
- **"22/32" does not survive.** Under consistent rules the "no coverage" figure ranges from 19 to 41. The split mostly records which generated stages happened to receive stage issues.
- **Some rows are not backlog.**
  - G47 cannot work for today's array types under Ada's own rules.
  - G54 already has a recorded disposition.
  - G32, G41 and G51 have negligible everyday value.
  - G27, G29, G37 and G46 belong to families the generated progression already carries.
- **Several overlooked gaps matter more than counted ones.** Procedures cannot print. String bounds cannot be read as values. `Natural` and `Positive` are unusable. A rejected program gets one fixed message with no location.
- **No defect in admitted programs was found** by any of the five passes; none searched exhaustively.

My regrouping: 42 rows fall into 11 candidate packages, 7 need only a recorded "no expansion planned" decision, and 5 belong to the long-range horizon. Expression calls plus ordinary operator spelling remains the strongest first usability increment. Whether it goes ahead of the Ravenscar queue is the owner's decision.

## 2. Coverage

| Role | Scope | Outcome | Reported coverage |
| --- | --- | --- | --- |
| callables | G01–G25 | Complete, nonempty | All 25 IDs dispositioned |
| values | G26–G52 | Complete, nonempty | All 27 IDs dispositioned |
| coverage | G53–G54; issue mapping and counts for all 54 | Complete, nonempty (second attempt) | 24 of 121 open bodies read in full, 97 keyword-searched |
| completeness | Discovery before opening the inventory, then all 54 | Complete, nonempty (second attempt) | Found 42 of 54 rows independently; about 100 open bodies by title only |

**Run history.**
- One native Workflow ran four `planning-reviewer` agents, requested as `claude-fable-5-2` at max effort, behind one barrier.
- The host's background wait ceiling stopped the first run after callables and values finished.
- I resumed the same run ID with the script unchanged. The two finished results came from cache and only coverage and completeness ran again.
- The completion notice reports four agents done, none failed or empty.
- Specialists did not see each other's reports. No ID is unreviewed.

**What I checked myself.**
- Read in full: `language.md`, `oracle.md`, `AGENTS.md`, `docs/planning.md` and `docs/ravenscar-tasking-plan.md`.
- Read in part: the catalogue, `roadmap.md`, `development.md`, capability records and samples.
- Issue bodies: #3, #4, #6, #11, #12, #33, #92, #93, #395, #398, #417, #418, #421, #422 and closed #425.
- Re-checked against source every specialist claim that changes a disposition (cited inline below).
- Not re-checked: most sample line references, `tests/test_scalar_procedures.py`, and the "writable today" remnant tasks.

## 3. Corrected counts

### What reproduces

- 27 + 27 + 2 subreport rows make 56. Merging C16+C17 and C26+R1 gives 54.
- There are 121 open issues: 79 findings, 31 work packages, 8 follow-ups, 3 stages.
  - 93 sit in the deferred Unbounded programs milestone.
  - Only #11, #12, #395 and #417–#422 carry language features.
  - No `type: decision` issue is open.
- Of 44 generated stages, #11, #12 and #395 hold Stages 2–4, leaving 40 without a stage issue.
- 0 of 54 rows have dedicated scoped coverage.

### What does not hold: 22/32

The coverage specialist reclassified all 54 under single consistent rules:

| Rule | No coverage | Umbrella |
| --- | --- | --- |
| Published | 22 | 32 |
| Inventory's own definitions, G53 corrected | 23 | 31 |
| Any touched construct area has an open stage issue | 19 | 35 |
| Every touched area has an open stage issue | 36 | 18 |
| An open issue names the form as an explicit question | 41 | 13 |

The completeness specialist independently got about 28/26. I reproduced the published 22 as three unlike groups:

- 12 rows that no open body mentions (G01, G17–G21, G23, G32, G33, G37, G38, G54).
- 7 mixed function/procedure rows (G02–G06, G16, G24) labelled uncovered, although #11 names procedures at the same area level that makes G15 "umbrella".
- 3 String rows (G34–G36) labelled untracked, although #395 names their boundary.

The G53 merge also relabelled an "Untracked" subreport row as umbrella; #33 I12 literally says local use clauses "are untracked".

Robust statements: none has dedicated coverage; about a dozen have no mention anywhere; about a dozen are named admission questions in #11, #12 or #395; the rest are area-level.

### "No ticket" is mostly the designed state

- `docs/planning.md:207–209` says to create stage issues "for the next few stages only".
- Six of the 40 unticketed stages (5, 6, 8, 9, 10, 28) are partially delivered broad identifiers holding 365 assessed tasks. Ticketed Stages 2–4 hold 27. Owner-selected milestones overtook the generated order.
- The inventory over-reads `roadmap.md:1386–1393`. That text is the completion criterion of the owner's 2026-10-12 consolidation (`docs/session-memory.md:5087–5103`), not a standing per-residual ticket duty.
- The standing duty is `docs/planning.md:211–216`, and it is half met. The roadmap records partial admissions, but the stage bodies lag: #11 lists three samples where the render has one, and #12 lists 15 where it has 11.

### The framing I would use

- 11 candidate packages cover 42 rows; 7 rows are decision-only; 5 are horizon.
- Counted by separately deliverable outcome, the same material is somewhere between 60 and 80 items.
- Section 5 adds about 16 forms and decisions the inventory missed.

## 4. Disposition of G01–G54

"L" is `language.md` at the frozen commit. Group: K1–K11 are the candidate packages in section 6; D is decision-only; H is horizon.

| ID | Rule | Open-issue reality | Lead disposition | Group |
| --- | --- | --- | --- | --- |
| G01 | L598–602, 565–570, 838–840 | None; Stage 8 `functions` has no issue | Keep; tier by position; declaration initializers separable | K1 |
| G02 | L552, 683 | #11 names procedures only | Keep, narrowed to Main-local routines | K3 |
| G03 | L565–570, 681–683 | #11 names procedures only | Keep; split function early return from procedure `return;` | K4 |
| G04 | L537, 648, 905 | None | Record "no expansion planned" | D |
| G05 | L537–542, 648–649 | None | Merge: procedure half joins K2; function half is only a constant until G16 lands | K2 |
| G06 | L527, 544–547 | None | Split: omitted `in` is a candidate but needs the 7-byte capacity argument re-derived; grouped names go to one convenience decision | K3 |
| G07 | L556, 578–581 | #11 "subtype declarations" | No plan; Main-level subtypes are already visible in bodies | D |
| G08 | L549–563, 681–683 | #395 names String parameters, not locals | Merge: no value alone; output-argument Strings go to K2, locals follow G10 | K10 |
| G09 | L556, 653, 1114–1115 | #12 area | Keep; depends on G02 and G42 | K7 |
| G10 | L529, 541, 652 | #395 names String parameters only | Split: Character formals/results near; String formals blocked on a typing decision; String results horizon | K10 |
| G11 | L652–654, 1096–1097 | #11 "parameter modes"; #12 area | Split: `in out` near; `out` needs whole-array assignment | K7 |
| G12 | L541, 1110–1115 | #12 area | Later; needs G09 and G44 | K7 |
| G13 | L603–608, 703–705 | #12 names aggregates | Small rider | K7 |
| G14 | L706–711 | #11/#12 area | Split: single component low; two components of one array is research | K7 |
| G15 | L658–677, 844–847 | #11 procedures area | Keep, later | K4 |
| G16 | L552, 572–574, 869–873 | None | Split: earlier immutable constants near; mutable outer objects later | K3 |
| G17 | L869–872 | None; enlarges #419 caller analysis | Keep, later | K3 |
| G18 | L826–827 | None; Stage 28 `packages` | Keep near; bundle body-private constants | K11 |
| G19 | L808–809 | None | No plan now; cross-unit elaboration calls are an Oracle boundary | D |
| G20 | L738–743, 876–877 | None; unit bounds are a named milestone-28 decision | Later; star of independent packages first | K11 |
| G21 | L811–814 | None | Merge with G20 as its first increment | K11 |
| G22 | L876, 817–819 | #12 area only | Split: private array state mid-term; exported arrays later | K11 |
| G23 | L876 | None | Later; exported constants are a cheap rider | K10 |
| G24 | L572–574, 681–683, 876–878 | #11 procedures area; #421 "safe output ownership" | Keep; split output, validity query, Reject, package output | K2 |
| G25 | L528, 540–541, 1035 | #12 area | Merge: Boolean-array parity | K8 |
| G26 | L313–320 | #11 "subtype declarations" | Keep, small | K5 |
| G27 | L319–320, 353–357 | #11 names conversions | Adds nothing until distinct integer types exist | H |
| G28 | L387–388, 427–428 | None; belongs to `integer-division` (Stage 6) | Keep, small | K1 |
| G29 | L387–388 | None; its own Stage 29 | Automatic discharge unverified | H |
| G30 | L359–380 | #11 "operators" | Keep; split three ways (see notes) | K1 |
| G31 | L319–320, 481–482, 1309–1315 | #11 names 'Image | Split: `S'Image (X)` and `X'Image` on Integer near; other Images broader | K9 |
| G32 | L1599–1604 | None | No plan | D |
| G33 | L928–932 | Probe refusal in #396; workaround recorded | Keep, later; already recorded as "a possible convenience" | K9 |
| G34 | L944–945, 977 | None | Keep near; also covers Character output | K9 |
| G35 | L947–954, 1348–1349 | #395 names it only as an excluded boundary | Keep; the only row that adds capability, since input cannot be inspected today | K9 |
| G36 | L969–977 | #395 exclusion list | Later; blocked on the conditional-slice decision | K9 |
| G37 | L1595–1596 | None; its own Stage 27 | Little use until String arrays exist | H |
| G38 | L1572–1581, 1590–1597 | None | Merge into String bounds as values (N-01) | K5 |
| G39 | L1035–1037, 1148–1153 | #12 "array types" | Merge: Boolean-array parity | K8 |
| G40 | L1124–1128, 1189–1193 | #12 area | Merge: parity | K8 |
| G41 | L997–1005, 1035–1037 | #12 "array types" | No standalone plan; rider only | D |
| G42 | L1039–1047, 1056–1063 | #12 names aggregates; measured `others` refusal recorded | Split: `(others => E)` near with an explicit cell limit; other spellings no plan | K6 |
| G43 | L1009–1015, 1067–1070 | #12 "index forms" | Keep; one nesting level | K6 |
| G44 | L1000–1005, 1110–1113 | #12 area | Keep; three sub-forms, named types only | K6 |
| G45 | L1110–1111, 1191 | #12 area | Merge with G44 | K6 |
| G46 | L1110–1111, 1191–1192 | None; `unconstrained-arrays` (Stage 17) | Needs unconstrained arrays to be useful | H |
| G47 | L1111, 1192 | #12 lists a task since delivered with loops | Reject as a near-term item | H |
| G48 | L1272–1277, 1302–1304 | #12 area | Split: read-only iteration over mutable arrays near; element writes later | K7 |
| G49 | L1190–1191, 1266–1269 | #12 area | Merge: parity, low | K8 |
| G50 | L560–561, 1272–1273 | #12 area | Keep; good value for cost | K7 |
| G51 | L481–482, 1199–1203 | #11 "for-loop forms" | No plan | D |
| G52 | L1222–1223 | None; belongs to `while-loops` (Stage 7) | Keep near | K4 |
| G53 | L184–191, 861–862 | #33 I12 for local use only | Split: `use P` later; local `use`, `use type` and renamings to a decision | K11 |
| G54 | L288–292, 1672–1679 | None; recorded as direction | Already-recorded limit; drop from the residual count | D |

### Notes on rows where inherited rules change the scope

- **G30 (operator spelling)** splits into three:
  - A single operator at an already delimited position (`A (I + 1)` instead of today's `A ((I + 1))`) and a sign on a name raise no association question.
  - Mixed precedence (`A + B * C`) is fixed by Ada's grammar.
  - Same-level chains (`A + B + C`) need an owner decision. Ada RM 4.5(13) lets a compiler reassociate them, and SPARK assumes it does not. `docs/trusted-boundary.md:1094–1115` accepts the reassociation advisory for named compiler units only, and application audits fail unlisted warnings (L1867–1868).
- **G47 (array concatenation).** Under RM 4.5.3(6),(8) the result of concatenating constrained arrays takes the index subtype's lower bound and must fit its range. Two whole objects always fail that check.
- **G19 and G20 (package elaboration, multiple packages).** SPARK RM 7.7 rule 10 requires `pragma Elaborate_All` for elaboration-time calls into another unit, and the Oracle permits one pragma. Without pragmas only body-less units are "known to precede". That exclusion is an Oracle boundary, not backlog.
- **G02, G05, G16 (routine parity).** Package routines already bind formals and captured state before locals (L834–835, catalogue line 35). `tests/test_library_packages.py:292–297` pins the captured-state case. These rows are parity gaps between two routine models, which lowers their risk.
- **G11 (`out` array formals).** SPARK requires complete initialization before return and the opt-out is an author aspect. `in out` avoids the problem.
- **G54 (argument initializer).** `docs/roadmap-history.md:275, 285–287` records that the initializer "remains first and unique; new positional-argument APIs are a separate capability".

### Where specialists disagreed

| Row | Positions | Lead resolution |
| --- | --- | --- |
| G06 | callables: one increment; coverage: low; completeness: split | Split as in the table |
| G07 | callables, completeness: no plan; coverage: keep, low | No plan |
| G12, G13 | callables: dependent research / small keep; coverage: keep; completeness: later | Later tier and rider of K7 |
| G15 | callables, coverage: keep; completeness: no plan | Keep as a later tier; `docs/scalar-procedures.md:162` calls the rule temporary |
| G19 | callables: no plan; coverage: keep; completeness: later | No plan now, with the Oracle boundary recorded |
| G20, G21 | callables: dependent research; coverage, completeness: keep | Later tier of K11, G21 first |
| G27, G29 | values: defer / research first; coverage: keep; completeness: no plan | Horizon; both have generated stages (39, 29) |
| G32, G41, G51 | completeness: reject as backlog; values, coverage: very low | Decision only |
| G33 | values: already dispositioned; coverage, completeness: keep | Later tier of K9, citing `docs/bounded-string-building-samples.md:527` |
| G36 | values: keep but blocked; coverage: low; completeness: no plan | Later tier, blocked on N-11 |
| G40 | values: batch with String bounds; others: Boolean parity | K8; it shares query machinery with K5 |
| #395 body | coverage: current; values, completeness: name the text residuals | Body is current; adding named residuals is optional |
| Tracking | coverage: record plus roadmap rows; callables, completeness: six to ten Backlog issues | Owner decision 1 |

## 5. Additions the inventory missed

"Found by" lists independent passes. Line evidence I re-read is marked ✓.

| ID | Missing form or decision | Evidence | Found by | Goes to |
| --- | --- | --- | --- | --- |
| N-01 | String `'First`, `'Last`, `'Length` as Integer values; `'Range` loops | L359–363, 1124–1128 ✓; `samples/rosetta_reverse_a_string.adb:8–11` hard-codes `1 .. 3` and `7 - Index` ✓ | All four, lead | K5; absorbs G38 |
| N-02 | Subtype attributes (`S'First`, `Integer'Last`); subtype marks as loop or index ranges | L319–320, 353–355 ✓; catalogue `"attributes": false` ✓ | values, coverage, completeness, lead | K5 |
| N-03 | Predefined `Natural` and `Positive` | L271 ✓; only mention is L749 ✓ | values, coverage, completeness, lead | K5 |
| N-04 | Constrained String declarations and fill, e.g. `String (1 .. 80) := (others => ' ')` | L260 ✓; `samples/rosetta_string_append.adb:4` pads a literal by hand ✓ | All four, lead | K9; prerequisite of String formals |
| N-05 | Input-only Main-local procedures (inventory's "broader" B09) | Catalogue line 1628 ✓; L648–649 ✓; driver `rosetta/l/leonardo-numbers/silver.md:9` ✓ | callables, coverage, completeness, lead | K2; prerequisite of G24 |
| N-06 | String expressions as output arguments inside routine bodies | L562–563, 679–683 ✓ | callables | K2 |
| N-07 | Output of non-String values: Character, Integer without Image's leading blank, Boolean | L944–945, 1309–1315 ✓; `samples/rosetta_fizzbuzz.adb:13` prints ` 1` ✓ | values, coverage, completeness | Decision 9; the audit two subreports defer this to never ran |
| N-08 | Expression functions | Rejection pinned at `tests/test_scalar_functions.py:70` ✓; absent from the exclusion lists | callables | Rider on K1 or a recorded limit |
| N-09 | Package-body private constants and subtypes | `src/silver_output_profile.adb:9439` ✓ | callables, lead | K11 with G18 |
| N-10 | Specification-level variables | `src/silver_output_profile.adb:8654` ✓ | callables | Record as a limit with its reason |
| N-11 | Conditional nonstatic slices: a repair recorded as undecided | L1365–1373 ✓; `docs/reviews/interim-review-0d30841795-20261105.md:159` ✓ | values, completeness | Decision 8; blocks G36 |
| N-12 | Rejection diagnostics | `README.md:482–484` ✓; #4 defers an explanation channel ✓ | callables, completeness | Tooling; decision 13 |
| N-13 | `while` loops have no decision record | L1222–1223 ✓; Stage 7 holds 109 samples ✓ | completeness | Decision 10 |
| N-14 | Failure status and input beyond one String | `Reject` exists only in the argument shell (L1463) ✓ | completeness | Direction; candidate drivers |
| N-15 | Declaration conveniences treated inconsistently: grouped formals counted, multi-name objects filed as deliberate, named numbers unlisted | Inventory subreports | completeness, coverage | Decision 11 |
| N-16 | Stage 2 and 3 remnant assessments look stale | `rosetta/l/law-of-cosines-triples/silver.md:9` allows "three loop blocks" ✓; expressibility unverified | coverage, values, lead | Decision 12 |

Two smaller items from single specialists should keep a line somewhere:
- Functions calling procedures, and package completion order tied to specification order (callables).
- The recorded but unticketed recommendation to probe arrays of fixed-length Strings, at `docs/bounded-string-building-samples.md:527` (values).

Illustrations (statically reasoned, unexecuted):

```ada
--  G01: rejected today; the admitted shape is "Prime := Is_Prime (N); if Prime then".
if Is_Prime (N) then Silver_IO.Put_Line (Integer'Image (N)); end if;

--  G24 + N-05: rejected twice (no writable formal; output in a procedure body).
procedure Show (N : in Integer) is
begin
   Silver_IO.Put_Line (Integer'Image (N));
end Show;

--  N-01: rejected; samples hard-code the bounds instead.
for I in Text'Range loop ... end loop;
```

## 6. Recommended groupings

These are planning hypotheses. None is authorized, and the 2026-11-22 Ravenscar order (#417–#421, then #422) is unchanged. Every G ID appears once.

| Package | First tier | Later tiers | Named exclusions | Existing home |
| --- | --- | --- | --- | --- |
| K1 Calls and operators in ordinary expressions | G01 at statement level (Boolean call as a condition; Integer call as relation operand, Image or output argument, cell RHS, return, single-depth actual; then arithmetic, subscripts, bounds); G30 single-operator and mixed-precedence forms; G28 | G01 in declaration initializers; N-08 | G30 same-level chains; package initializers (Ada elaboration order) | None; #11 "operators" |
| K2 Procedures that act | G24 output from Main-local procedures, with N-05, N-06 and G05's procedure half | Validity query; Reject; package and task output | Effectful functions (need an author aspect, so Oracle-bound) | #11 procedures area; #421 |
| K3 Main-local parity with package routines | G02; G16 for earlier immutable constants; G06 omitted `in` | G05 function half; G17; G16 for mutable outer objects | Grouped formal names (N-15) | None |
| K4 Exit and return flow | G03 function early return, keeping the terminal return; G52 `exit` and `exit when` from the innermost loop | G03 procedure `return;`; G15 | `while` (N-13) | None |
| K5 Bounds, lengths and subtype names | N-01 for fixed-bound Strings; G38; N-03; N-02; G26 | Input-dependent String lengths as values | — | #11 nominal |
| K6 Array authoring and whole-array values | G42 `(others => E)`; G43; G44 with G45 | — | Other aggregate spellings | #12 names aggregates and index forms |
| K7 Arrays across calls and iteration | G11 `in out`; G50; G48 read-only iteration | G09; G13; G14 single component; G11 `out`; G12; G48 element writes | G14 component pairs | #12 area |
| K8 Boolean-array parity | G39, G25, G40, including queries on Boolean-array formals | G49 | — | #12 area |
| K9 Text inspection and composition | G34; N-04; G31 on Integer | G35 (static positions under a minimum-length fact; bare index of a `'Range` loop); G33; G36 | General symbolic indexing; resizing | #395 |
| K10 Text across callables | G10 Character formals and results; G08 Character locals | G10 String formals; G08 String locals; G23 | Unconstrained String results | #395 names String parameters |
| K11 Package growth | G18 with N-09; G22 private array state | G21 then G20; G53 `use P`; G22 exported arrays | Cross-unit elaboration-time calls | None; milestone-28 unit bounds |

- **Decision-only** (record "no expansion planned" or "not now"): G04, G07, G19, G32, G41, G51, G54, plus the G53 local-use half and N-10.
- **Horizon** (already carried by generated stages): G27, G29, G37, G46, G47.

## 7. Next-work recommendation

The four specialist rankings agree at the head: expression calls first, procedures that print second (callables, coverage, completeness), then returns, exits and routine parity. My order of candidates:

1. **K1 first tier.**
   - It touches nearly every program.
   - G01 and G30 rework the same scalar reader and source proof, so one batch pays that cost once.
   - Richer expressions will hit the 63-operator and 4,096-byte caps sooner, which is #92's recorded trigger.
2. **K2 output tier.**
   - The Rosetta rubric itself assumes "input and output happen in procedures" (`rosetta/assess.js:128`).
   - The precise `scalar-procedures` identifier appears in two task records, while broad `procedures` appears in 1,229 task surfaces. That is my grep of `rosetta/coverage.json`, which includes stale and excluded assessments.
   - #421 must decide output ownership anyway.
3. **K4 and K3 first tiers.** Both are small, and the package model is a precedent.
4. **K5 first tier and G42 `others`.**
   - The sieve sample writes 99 explicit `True`s.
   - `others` has a measured refusal on record.
5. **G35 after N-01.** This is the only item that adds capability rather than convenience.

Points for the owner on sequencing, not a recommendation to reorder:

- #417's protected functions and #420's time arithmetic will meet the same "call or operator inside an expression" question as G01 (callables).
- G17 enlarges the call chains #419 must analyse.
- Under Oracle item 12, each sequential feature added before tasking enlarges the #417–#421 composition surface, and each added after must be proved against tasking (coverage). Either order needs the excluded compositions stated.

Rosetta ordering cannot surface most of these gaps. The assessor vocabulary has no identifier for precedence, calls in expressions, early exit, `others`, predefined subtypes or effectful procedures, and the rubric says to embed example data (`rosetta/assess.js:154`). Completeness proposes five small non-Rosetta drivers:

- A conversion table with a printing helper.
- A self-checking test of a small package.
- Statistics over the argument's characters.
- An integer argument driving a table.
- A bounded stack package with an in-place sort.

These fit the roadmap's existing "Language surface direction" section.

## 8. Minimal planning fixes

1. **Record this reconciled audit once**, as a dated `docs/` record in the pattern of `docs/restrictions-capacity.md`, plus one short roadmap table of proposed, unselected packages and the decision-only list. #442 may already be that home; I did not read it.
2. **Execute the existing stage-issue duty.** Refresh the #11 and #12 bodies from the current render. #395 is current.
3. **Open one `type: decision` issue** for section 9. The label exists, none is open, and `AGENTS.md` has every session read open decisions.
4. **Add one closeout checklist line, not a gate.** Each new catalogue `false` flag or "remain outside" sentence gets one disposition word (candidate, deliberate or direction) in the capability record.
5. **Use a parity matrix as the residual detector at closeout.** Compare Main-local against package routines, Integer against Boolean arrays, and arrays against Strings for bounds queries. It found the gaps that prose scanning missed.
6. **Housekeeping.**
   - Tick #33 I12 with the G53 local-use disposition.
   - Decide #396, an open work package for the stopped Worca chain.

I would not adopt the inventory's repair item 3 as a per-residual ticket duty, nor its statement that the repair "should precede another broad feature-selection decision". That is a reordering the owner has not selected.

## 9. Owner decisions

| # | Question | Alternatives | Blocks |
| --- | --- | --- | --- |
| 1 | Tracking granularity | Record plus roadmap rows, issues only on selection (current policy); a few #395-style proposal issues for the leading packages; per-row issues (nobody recommends) | Any filing |
| 2 | Order relative to #417–#421 | Keep the order; interleave K1, possibly with K2 output; a second consolidation like 2026-10-12 | Next-unit selection |
| 3 | Same-level operator chains | Extend the pinned-GNAT premise and the advisory allowance to applications; keep parentheses there | G30 chains only |
| 4 | Assurance style for effects in procedures | Every body guards itself over its full domain; derived may-output and must-reject summaries enforced at call sites | G24 scope; informs #421 |
| 5 | Calls in declaration initializers | Interval-valued snapshots; admission-time evaluation; explicit exclusion | G01 scope statement |
| 6 | String formal typing | Unconstrained formals plus bounds attributes; named constrained String subtypes; no plan | G10 String, G23 |
| 7 | Array cell capacity once `others` exists | An explicit per-object and total limit | G42 |
| 8 | Conditional nonstatic slices | Keep as a no-plan limit; authorize a probe of the narrower rule | G36 |
| 9 | Non-String output route | Language forms (G34, G31); verified library operations | N-07 |
| 10 | `while` | `for` plus `exit` only; admit outside functions with #418's semantics; defer until Ravenscar delivers | N-13 |
| 11 | Confirm "no expansion planned" | The decision-only list; one answer for the convenience trio in N-15 | Closing those rows |
| 12 | Reconcile Stage 2 and 3 remnant assessments | Authorize a targeted re-assessment; leave as is | Whether #11's stage empties |
| 13 | Diagnostics | Has #4's deferral trigger occurred? | N-12 |
| 14 | Drivers | May a named non-Rosetta driver motivate a batch? `docs/planning.md:126–127` asks for Rosetta tasks | Driver choice for K2, K9, K11 |

My recommendation on decision 1 is the record plus roadmap rows, with proposal issues only for the packages the owner wants to keep choosing among. #395 is the precedent for a proposal ticket filed at the owner's request.

## 10. Record-accuracy notes

None of these is a behaviour defect.

- L542–544 and L651–656 present inline range constraints on formals as Silver scope restrictions that are "not Ada rules". Ada RM 6.1(15/5) requires a subtype mark there.
- L291 says "in this milestone", a dangling qualifier in the current-language specification.
- Catalogue lines 179 and 369 describe the shared name environment without named array types or subprograms (completeness; I confirmed the text).
- The full-parenthesization purpose ("Grouping preserves the selected evaluation order") is in `docs/for-loops-integers.md:60` but not beside the rule in `language.md`.
- `inventory/values.md:36` attributes an `others` mention to #395; that body contains none.

## 11. Limits and uncertainties

- **Static reading only.** No probe, proof or test was run. Costs are unassessed and I give no time estimates.
- **Issue coverage is partial.** About 97 open bodies were keyword-searched rather than read, nearly all in the deferred Unbounded programs milestone. The snapshot has no comments or board fields, so "body stale" is verified and "issue stale" is not.
- **Unverified toolchain behaviour:**
  - whether application proofs would emit the reassociation advisory (GNATprove issues it only under `--pedantic`);
  - how the pinned producer treats `**`, `S'Image` and `X'Image`;
  - whether flow analysis accepts any loop-initialized `out` array;
  - whether any narrower conditional-slice rule is sound.
- **Unverified reading.** Package-routine initializers reading formals rest on specification and catalogue text; only the captured-state case is test-pinned.
- **Rosetta figures.** #395's unlock counts are cited, not recomputed. My surface-identifier counts are raw greps.
- **Not inspected:** Lean sources, evidence packets, and most of the recognizer beyond the cited ranges.
- **Settings.** Model and effort are as requested in the workflow script. I cannot verify runtime settings and report no cost or elapsed data.
