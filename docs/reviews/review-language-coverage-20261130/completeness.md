# Completeness and developer-surprise review of the Silver residual inventory (G01–G54)

Role: completeness specialist. Target: merged main `53240e2e603a7b096eab471e6c49a6043cc3aee9`, frozen worktree. Read-only: nothing was executed, built, proved or changed. Every source example is statically reasoned and unexecuted. I report no runtime, cost or elapsed figures.

Path convention: W = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree`, IN = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs`. A bare `:NNN` cites `W/language.md`. `#N` cites the body in `IN/issues/N.json`. `SPARK-RM/` is `W/references/spark/16.1/docs/lrm/source/`.

## 1. Verdict

**Accept the 54 rows as accurate evidence; do not accept "54 (22/32)" as a measurement.**

- **Row accuracy holds.** Every G row's exclusion matches `language.md`. I found no G row with a dedicated open issue, and none fully delivered.
- **The count is a grouping artefact.** G01 bundles at least eight positions and G42 about six aggregate forms, while G32, G41, G45, G46, G47 and G51 are single low-value forms.
- **The 22/32 split is not stable.** Applying the inventory's own definition consistently moves six rows (E9 below), giving about 28/26.
- **The inventory is incomplete at its own granularity.** Working from `language.md`, the catalogue and samples before opening it, I found ten adjacent omissions it does not list (section 4).
- **Two near/far placements are wrong.** Procedures with only `in` formals (callables B09) are a precondition for G24's main use. General `while` (values B09) needs an owner decision record, not silence.
- **Eight rows omit an inherited Ada/SPARK or Oracle boundary** that changes their scope (section 5).
- **Rosetta ordering cannot surface these gaps by construction** (section 8).

A more defensible framing: roughly 50–65 named residual forms, in eight coherent packages, about a dozen deliberate-limit decisions, and separately visible broader families. No demonstrated defect in admitted programs was found; one catalogue wording staleness is in section 9.

## 2. Reviewed coverage and order

Discovery came first; `IN/inventory/` was opened only afterwards.

- **Read in full:** my role prompt; `oracle.md`; `AGENTS.md`; `language.md` (all 1,959 lines); `docs/planning.md`; `docs/ravenscar-tasking-plan.md`; `docs/language-generalization.md`; `rosetta/README.md`; `src/silver_io.ads`; `src/silver_arguments.ads`; 17 sample sources.
- **Read in part:** `roadmap.md` (1–807, 939–1052, 1320–1588); `development.md` (1–145); `README.md` (1–120, 448–547); `catalogue/silver.json` (1–200, 571–590, 1037–1075, 1132–1256, plus all construct ids); `rosetta/assess.js` (1–200); `rosetta/progression.md` (1–200, all stage headers, Stages 18/20/23/26/35); `src/silver.adb` (680–772); `tests/test_library_packages.py` (1–140, 225–424); cited sections of capability records and the SPARK reference.
- **Issue bodies read:** #2, #3, #4, #5, #6, #11, #12, #22, #33, #92, #93, #395, #398, #417, #418, #421, #422. #396 was grepped only. All 121 open issues were checked by index title.
- **Inventory read after discovery:** `report.md`, `callables.md`, `values.md`, `roadmap.md`, `residual-items.json`.

## 3. Independent discovery and reconciliation

Of the 54 rows, 42 were on my independent list. Twelve were not: G06, G13, G15, G32, G36, G41, G44–G47, G50, G51. I count G06 (omitted `in`) and G44 (whole-array copy) as real misses on my side; the rest have low everyday value.

| Area | Matched inventory rows | Found independently, absent from G01–G54 |
| --- | --- | --- |
| Expressions | G01, G28, G29, G30 | `Integer'Min/'Max` and subtype `'First/'Last` (N-03) |
| Declarations | G07, G26, G27 | `Natural`/`Positive` (N-01); String constraints (N-04); named numbers (N-09) |
| Control flow | G03, G52; `while` as values B09 | `for I in S` (N-03); `while` decision record (N-08) |
| Callables | G02, G05, G08–G12, G14, G16, G24, G25 | none |
| Packages | G17–G23, G53 | body-private constants (uncertain, section 10) |
| Strings and Characters | G31, G33–G35, G37, G38 | String attributes and traversal (N-02); non-String output (N-05) |
| Arrays | G39, G40, G42, G43, G48, G49 | array index given by a subtype mark (N-03) |
| Input, errors | G54 | failure status, numeric input, stderr, more arguments (N-06) |
| Tooling | none | rejection diagnostics (N-07) |

## 4. Enrichment candidates

**N-COMPLETENESS-01 — Predefined `Natural` and `Positive` as subtype marks.**
- Evidence: `:271` admits only `Integer` or an earlier named subtype; `:313-316`, `:538-539`. The names appear only as excluded package identities (`:749`). `W/samples/rosetta_sum_digits_of_an_integer.adb:4` declares its own `Natural_Input`.
- Impact: `Count : Natural := 0;` is rejected. The author must first write `subtype Natural is Integer range 0 .. 2147483647;`, which is legal today (`:242-246`).
- Mapping: no issue; #11 "ranged subtypes" is nominal. Related to G26.
- Dependencies: predefined-name hiding as for `Integer`/`Boolean` (`:470-476`, `:486-498`). Same check classes as named subtypes.
- Confidence: high that it is excluded; medium that it is cheap.

**N-COMPLETENESS-02 — String bound and length queries as scalar atoms, and String traversal.** Forms: `S'First`, `S'Last`, `S'Length` in scalar expressions, `for I in S'Range`, `for C of S`.
- Evidence: scalar atoms at `:359-362` and `W/catalogue/silver.json:1135-1144` contain no String attribute. Queries admit Integer-array prefixes only (`:1124-1128`). Loop ranges: `:1199-1202`. Element iteration is Integer arrays only (`:1266-1273`).
- Impact: samples hard-code bounds: `rosetta_reverse_a_string.adb:8-11` (`1 .. 3`, `(7 - Index)`), `rosetta_palindrome_detection.adb:8-9,19-20`, `rosetta_selective_character_replacement.adb:10`.
- Mapping: none. G40 covers Boolean arrays only. G38 only widens the special length predicate (`:1572-1580`) and should merge here.
- Dependencies: none for fixed-bound Strings (exact metadata, like #410's queries). The input-dependent variant belongs with G35.
- Confidence: high.

**N-COMPLETENESS-03 — Scalar subtype queries and subtype marks as ranges.** Forms: `Integer'First/'Last`, `S'First/'Last`, `for I in S loop`, `array (S) of T`, optionally `Integer'Min/'Max`.
- Evidence: `:319-320` excludes subtype attributes; `:353-355` says a subtype name is never an iterable; array index grammar is `L .. H` only (`:997-1005`).
- Impact: bounds are written twice: `rosetta_primality_by_trial_division.adb:4,22`, `rosetta_factorial.adb:4,20`, `rosetta_fibonacci_sequence.adb:4,28`.
- Mapping: #11 nominal. G31 covers only `'Image`; G51 covers only Boolean loops.
- Dependencies: none (static metadata).
- Confidence: high excluded; medium value.

**N-COMPLETENESS-04 — Fixed-size String buffer declarations.** Forms: `S : String (1 .. 80) := (others => ' ');`, `subtype Label is String (1 .. 8);`.
- Evidence: the declaration grammar admits bare `String` only (`:260`); atoms have no aggregate (`:1330-1333`); G42's scope is Integer and Boolean arrays.
- Impact: every buffer cell costs a source byte (`rosetta_string_append.adb:4`). It is also the only way to spell a fixed-bound String formal (E7).
- Mapping: #395 nominal.
- Dependencies: String storage accounting is source-derived (`:302-306`).
- Confidence: high excluded; medium value.

**N-COMPLETENESS-05 — Output of non-String values; an ownership gap between sub-audits.**
- Evidence: Character cannot be output or concatenated (`:944-945`); no Boolean Image (`:481-482`); Integer Image keeps its leading space, "No trimming" (`:1309-1315`); `Silver_IO` has only String `Item` (`W/src/silver_io.ads:18,29`). `IN/inventory/values.md:28` and `:95` hand Character output to the "root" audit, and `IN/inventory/roadmap.md:11-14` lists only R1 and R2.
- Impact: `rosetta_fizzbuzz.adb:13` prints ` 1`. A Character must be stored into a String cell before printing.
- Mapping: none.
- Dependencies: owner choice of route (Q3).
- Confidence: high on the gap.

**N-COMPLETENESS-06 — Failure status and input beyond one String.**
- Evidence: `Reject` exists only in the argument shell (`:1463`, `:156-157`); exactly one argument (`:1779-1783`); no text-to-Integer conversion; no stderr.
- Impact: a self-checking program can signal failure only by adopting the argument shell and its invalid-input obligations.
- Mapping: none; the inventory calls these "future generated candidates" (`IN/inventory/roadmap.md:16,36`). Rosetta places them at Stages 18, 20, 23, 26 and 35.
- Dependencies: trusted-boundary additions for any new operation.
- Confidence: high on facts; medium on priority.

**N-COMPLETENESS-07 — Rejection diagnostics (tooling, not language).**
- Evidence: `W/README.md:482-484`; one message at `W/src/silver.adb:701,727,738,748,764`.
- Impact: `X := X + 1;` and an interval violation forty lines later produce the same line, with no location.
- Mapping: #4 defers "a nonmembership explanation channel until their diagnostic value warrants". That deferral dates from 2026-10-13 (`W/docs/session-memory.md:4631-4633`), when the language was the String fragment.
- Dependencies: verified SPARK code; the channel must not affect membership.
- Confidence: high.

**N-COMPLETENESS-08 — `while` needs an owner decision record.**
- Evidence: excluded at `:1222-1223`. #395's table (cited, not recomputed) shows 725 candidates needing it and 68 unlocked by it alone. The rubric restricts it to procedures because functions need variants (`W/rosetta/assess.js:127,152`). Sequential termination is a constructed-semantics argument (`W/docs/assurance.md:206-216`), and #418 must already extend that model to persistent loops (`W/docs/ravenscar-tasking-plan.md:97-101`).
- Mapping: none; values B09 says "untracked".
- Confidence: medium.

**N-COMPLETENESS-09 — Declaration conveniences are treated inconsistently.** G06 counts grouped formal names as a residual, while `IN/inventory/roadmap.md:35` classifies multi-name object declarations as deliberate. Named numbers (`Max : constant := 10;`) appear nowhere; `:259-272` requires a type mark. One decision should cover all three. Confidence: high on facts; low priority.

**N-COMPLETENESS-10 — Record a few non-Rosetta drivers.** See section 8.

## 5. Corrections to existing rows

| Ref | Rows | Boundary or dependency the row omits | Consequence |
| --- | --- | --- | --- |
| E1 | G02, G05, G16 | Package routines already bind formals and captured state before local initializers (`:834-835`, `catalogue/silver.json:35`; captured-state case tested at `tests/test_library_packages.py:292-297`), admit zero-formal routines (`:820-821`) and read constants (`:833-834`) | Scope as parity; the exact-initializer model has already been relaxed once |
| E2 | G30 | Ada lets compilers reassociate same-precedence operators; SPARK assumes they do not (`SPARK-RM/names-and-expressions.rst:431-445`). The `operator-reassociation` advisory is classified only for named compiler files (`W/docs/trusted-boundary.md:1094-1109`), and application audits fail unlisted warnings (`:1867-1868`) | Split into G30a (single operator, mixed precedence) and G30b (same-level chains, Q2) |
| E3 | G14 | SPARK anti-aliasing (`SPARK-RM/subprograms.rst:1985-1998`) with value-based aliases for indexed components (`SPARK-RM/declarations-and-types.rst:553-556,577-587`) | `Swap (A (I), A (J))` needs a decidable index-distinctness rule; Silver facts are non-relational (`:446-449`) |
| E4 | G11 | The accepted array-initialization advisory "withholds a flow initialization fact" (`:1864-1867`) | Do `in out` first; `out` depends on G44 and G42 |
| E5 | G19, G20 | Elaboration-time calls into another unit require `Elaborate_All` (`SPARK-RM/packages.rst:2458-2465`); the Oracle permits one pragma (`W/oracle.md:6`) | Cross-package elaboration calls are an Oracle-boundary exclusion, not backlog |
| E6 | G24 | A printing procedure normally has only `in` formals, which `:648-649` forbids; the inventory leaves this outside the 54 | Fold callables B09 and G05 into G24 |
| E7 | G10, G08, G23 | Ada `String` formals are unconstrained, and Silver has no constrained String spelling (`:260`) | Split Character (by-copy scalar) from String; String needs N-04 or a per-frame symbolic length |
| E8 | G35, G33, G38 | No admitted loop can be bounded by the argument's length; Character comparisons add no facts (`:965-967`) | Treat as one input-text capability together with N-02 |
| E9 | split | #33 I12 literally says local use is "untracked" (G53). #395 lists String parameters as an exclusion (G08, G10). `abs`, `**` and `exit when` belong to identifiers at Stages 6, 29 and 7, which have no issue (`W/rosetta/assess.js:32-33,64`) | About 28/26, not 22/32; do not use the split for decisions |
| E10 | "40 stages" | Stages 5, 6, 8, 9, 10 and 28 are residual identifiers of delivered fragments | They overlap the 54 |

E2, E3 and E4 are statically reasoned. Whether the pinned producer emits those advisories or checks for application units needs the focused experiment `W/development.md:73-74` prescribes.

## 6. Disposition of G01–G54

| IDs | Disposition | Source lines | Open issue reality | Note |
| --- | --- | --- | --- | --- |
| G01 | Keep; tier internally | `:598-602`, `:565-570`, `:838-840` | none | Initializers conflict with exact elaboration values (`:341-351`); make that tier separable |
| G30 | Keep; split a/b | `:359-380` | #11 nominal | E2 |
| G28 | Keep; merge with G01/G30 package | `:387-388` | none | E9 |
| G24 | Keep; split output, argument-shell paths, Reject, package bodies | `:572-574`, `:681-683`, `:876-878` | none | E6 |
| G05 | Merge into G24 | `:537-543`, `:648-649` | none | Inert under the closed frame |
| G10, G08 | Split Character / String | `:529`, `:556`, `:640-641` | #395 mention only | E7 |
| G02 | Keep; parity package | `:552`, `:683` | none | E1; workaround at `rosetta_sum_digits_of_an_integer.adb:10,14` |
| G16 | Split constants / mutable outer objects | `:552`, `:572-574`, `:869-873` | none | Constants are the near item |
| G06 | Split | `:527`, `:544-547` | none | Omitted `in`: keep, re-derive the 7-byte capacity. Grouped names: N-09 |
| G03 | Keep; function return and procedure `return;` separable | `:565-570`, `:682-683` | none | Shares exit joins with G52 |
| G52 | Keep | `:1222-1223` | none | Post-loop scalar state is already widened (`:1248-1251`) |
| G42 | Keep; `others` first | `:1039-1047`, `:1056-1063` | #12 nominal | Needs an explicit cell-capacity rule; `rosetta_sieve_of_eratosthenes.adb:5-15` |
| G43 | Keep, small | `:1010-1015`, `:1067-1069` | #12 nominal | |
| G39, G40, G49, G25 | Merge: Boolean-array parity | `:1035-1037`, `:1127-1128`, `:1190-1191`, `:528` | #12 nominal | |
| G11 | Keep; `in out` first | `:641`, `:653`, `:1114-1115` | #12 nominal | E4; sort is inlined at `rosetta_bubble_sort.adb:18-30` |
| G14 | Keep with boundary | `:706-711` | #11/#12 nominal | E3 |
| G09, G50 | Keep with G11 | `:556`, `:560-561`, `:1272-1273` | #12 nominal | |
| G44, G48 | Split | `:1110-1113`, `:1302` | #12 nominal | Named types only; read-only mutable iteration first |
| G26 | Keep, small | `:313-320` | #11 nominal | With N-01 and N-03 |
| G34, G33, G31, G35 | Keep: text package | `:944-945`, `:931-932`, `:1309-1315`, `:952-954` | none; #11 for G31 | E8 |
| G38 | Merge into N-02 | `:1572-1580`, `:1590-1597` | none | |
| G18, G21, G17, G22, G20 | Keep: modular-library package | `:826-827`, `:811-814`, `:869-872`, `:876`, `:738` | none; #12 nominal for G22 | Sequence with Ravenscar unit-bound decisions |
| G53 | Split three ways | `:184-191`, `:862`, `:867-869` | none (E9) | `use P` near; local `use` and hiding are decisions |
| G04, G07, G15, G27, G29, G36, G54 | Deliberate-limit decision | `:905`, `:556`, `:658-677`, `:319-320`, `:387-388`, `:977`, `:288-292` | none or nominal | Record reason and "no plan" |
| G32, G41, G51 | Reject as backlog rows | `:1599-1600`, `:1035-1036`, `:481-482` | none or nominal | Negligible everyday value |
| G12, G13, G19, G23, G37, G45, G46, G47 | Broader or later | `:541`, `:603-607`, `:808-809`, `:876`, `:1595-1596`, `:1110-1113` | none or nominal | G19 per E5 |

All 54 IDs appear once.

Two deliberate restrictions make admitted features behave irregularly and deserve a recorded reassessment trigger:
- Slice endpoints must be static inside any conditional (`:1365-1373`). The append sample prints its prefix after `end if` for this reason (`rosetta_string_append.adb:19`).
- Loop bounds cannot read constant-array components (`:1205-1211`).

The largest research item is loop-carried accumulator bounds. Samples carry guards that never fail by author reasoning (`rosetta_factorial.adb:11-13`, `rosetta_sum_digits_of_an_integer.adb:19-21`), and a wrong bound would silently change a result. Keep this as named long-range direction, not a ticket.

## 7. Work packages and ranking

Nothing here displaces #417–#421. These are candidates for the next sequential-language selection.

| Rank | Package and IDs | Developer surprise | Usefulness | Dependencies | Proof-risk uncertainty |
| --- | --- | --- | --- | --- | --- |
| 1 | Everyday expressions: G01 (body tiers), G30a, G28 | Highest (`rosetta_primality_by_trial_division.adb:23-24`) | Every program | Budget accounting for calls (`:372-374`); Q2 for G30b | Moderate; concentrated in initializers and precedence source correspondence |
| 2 | Procedures that act: G24 output tier, callables B09, G05; optionally Character parts of G10/G08 | Very high | Broad | Ghost-output advisories in subprogram entities (`:1851-1858`); #421 "safe output ownership" | Moderate to high |
| 3 | Main-local parity: G02, G16 constants, G06 omitted `in`, G03 function return | High | Any helper | Capacity re-derivation (`:544-547`) | Low to moderate (E1) |
| 4 | Loop exits: G52, procedure `return;`; N-08 decision | High | Search loops | None for `exit` | Low to moderate; `while` unresolved |
| 5 | Predefined names and static queries: N-01, N-03, G26, N-09 | High for `Natural` | Broad | Hiding rules | Low |
| 6 | Array ergonomics: G42 `others`, G43, Boolean parity; then G11 `in out`, G14, G09, G50; later G44, G48 | High | Algorithms | Cell-capacity rule; E3, E4 | Moderate to high |
| 7 | Text: N-02 fixed-bound, G34, N-05, G31 subset, N-04; then G35, G33, symbolic N-02 | Medium to high | Text and all input handling | Q3 | Low, then moderate to high |
| 8 | Small modular libraries: G18, G21, `use P`, G17; then G22, G20 | Medium | Modularity | Unit-bound decisions (`W/roadmap.md:127-131`); E5 | Moderate to high |

Outside the ranking: N-07 (diagnostics, via #4) and N-10 (drivers).

Compared with the inventory's "most surprising" list, I add output from procedures, `others`, `Natural`/`Positive` and String traversal, and I rank whole-array transfer and package-to-local composition lower.

For tracking, package-level Backlog items with every ID named inside them, plus refreshed #11, #12 and #395, would cover this without 54 tickets.

## 8. Does Rosetta-only prioritization miss input, error and modularity needs?

Yes, structurally.

- The assessor's vocabulary has no identifier for precedence, calls in expressions, early exit or return, `others`, predefined subtypes or effectful procedures (`W/rosetta/assess.js:18-88`).
- The rubric tells assessors to use the smallest surface and to "embed the task's example data" (`W/rosetta/assess.js:154`).
- "Operator precedence" is assessed as a print-only Stage 1 task (`W/rosetta/o/operator-precedence/silver.md:3-9`).
- Input and error capabilities land at Stages 18, 20, 23, 26 and 35 (`W/rosetta/progression.md:1325`, `1441`, `1614`, `1750`, `1979`).
- Only 14 sample sources name `Silver_Arguments`, and two of them are `rosetta_*` samples.
- The roadmap already says the corpus "underrepresents input handling, failure outcomes, modularity and library design" (`W/roadmap.md:1359-1371`).

Five small drivers would cover the gap. None is admitted today.

| Driver | Exercises |
| --- | --- |
| Conversion table with a printing helper | Ranks 1, 2, 3, 5 |
| Self-checking test of a small package, with PASS/FAIL lines and a failing status | Ranks 1, 2, 8; N-06 |
| Statistics over the argument's characters | G35, G33, N-02; invalid and empty argument paths |
| Integer argument driving a table | N-06 text parsing; non-numeric and out-of-range paths |
| Bounded stack package plus an in-place sort | Ranks 6, 8 |

They can be recorded in the roadmap's existing "Language surface direction" section. No new framework is needed.

## 9. Possible mismatch (not a demonstrated failure)

`W/catalogue/silver.json:179` and `:369` describe the shared name environment without named Integer-array types or scalar functions and procedures. Lines `:893` and `:931` and `language.md:246-250` include them. This looks like stale informative metadata within #6's remit. I did not check the exporter or any behaviour.

## 10. Questions and uncertainties

Owner decisions:

1. **Termination.** May Main and procedures contain loops with no termination argument? Alternatives: keep `for` plus `exit` only; admit `while` outside functions, sharing #418's semantics; defer until Ravenscar delivers. Blocks only the values B09 disposition.
2. **Same-precedence chains.** Accept the pinned-GNAT left-to-right premise for applications, or keep parentheses mandatory there? Blocks G30 scope.
3. **Non-String output.** Language route (G34, G31) or verified library operations? Blocks N-05.
4. **Drivers.** May a named non-Rosetta driver motivate a batch? `W/docs/planning.md:126-127` asks for "concrete Rosetta tasks". Blocks driver choice for ranks 2, 7 and 8.
5. **Diagnostics.** Has #4's deferral trigger occurred?
6. **Style conveniences.** Are `Natural`/`Positive`, omitted `in`, named numbers and multi-name declarations wanted as ordinary Ada, or recorded as deliberate limits? Blocks rank 5 and G06.

Unverified points:

- Whether application proofs emit the reassociation advisory (E2).
- Which check class component-actual aliasing produces (E3).
- Whether package-routine initializers reading formals work as `:834-835` states; I found only the captured-state test.
- Whether exported package constants and subtypes are usable in Main's static bounds and array component marks.
- Whether body-private package constants are excluded; `:796-797` has no `constant`.

## 11. Coverage limitations

- Admission claims rest on `language.md`, the catalogue and selected tests. I did not read the recognizer (`W/src/silver_output_profile.adb`) or any Lean proof.
- About 100 open issue bodies were checked by title only, including #88–#91, #94, #119, #419, #420, #432–#435 and the Unbounded-programs findings. Closed delivery issues were not read.
- `roadmap.md` lines 808–938 and 1052–1320 were not read. `IN/inventory/roadmap.json` and `open-issues.json` were not opened.
- Risk and cost judgments are static reasoning. #395's counts are cited, not recomputed.
- All 54 IDs received a disposition. The 12 rows I had not flagged independently received a spec check only.

Files most relevant to this report:

- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/language.md`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/catalogue/silver.json`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/rosetta/assess.js`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/src/silver.adb`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/docs/trusted-boundary.md`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/references/spark/16.1/docs/lrm/source/names-and-expressions.rst`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/references/spark/16.1/docs/lrm/source/subprograms.rst`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree/references/spark/16.1/docs/lrm/source/packages.rst`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs/inventory/report.md`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs/inventory/residual-items.json`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs/issues/4.json`
- `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs/issues/395.json`
