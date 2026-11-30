# Coverage specialist report: issue coverage, count taxonomy and planning process

Path roots used below:
- `W` = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree`
- `I` = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs`
- `L` = `W/language.md`, `cat` = `W/catalogue/silver.json`.

All source examples are statically reasoned and unexecuted. No commands, probes or proofs were run.

## 1. Verdict and reviewed coverage

**Verdict: the inventory is a useful itemization with accurate citations, but "54" and "22/32" are not robust counts.**

- **Citations hold.** I checked the first-cited `language.md` rule for all 54 rows; every one exists at the cited lines.
- **Arithmetic reproduces.** 27 + 27 + 2 = 56 rows; two merges give 54; the 22/32 split follows from the subreports.
- **The split is fragile.** It follows no single stated rule. Under consistent rules, "no coverage" ranges from 19 to 36 of 54.
- **Dedicated coverage is zero.** No row has an open issue with scope and completion criteria. That is consistent with policy, not a breach of it.
- **The itemization is both over-split and incomplete.** At least 18 rows declare internal splits; several adjacent exclusions have no row at all (section 5).
- **Both of my primary rows should leave the residual count.** G54 is an already-recorded deliberate limit. G53 is mislabelled and should be split.
- **The smallest repair is not 54 tickets or a new completion gate.** It is to execute an existing stage-issue duty, record dispositions in one existing-pattern document, and ask the owner one decision.

**Read in full:**
- Role prompt, `W/oracle.md`, `W/AGENTS.md`, `W/development.md`, `W/docs/planning.md`, `W/roadmap.md` (1–1588), `W/language.md` (1–1958), `W/docs/ravenscar-tasking-plan.md`.
- All six inventory files under `I/inventory/` except `open-issues.json`; `I/issue-index.md`.
- Open issue bodies #2–#7, #11, #12, #22, #30, #32, #33, #92, #93, #395, #396, #398, #405, #417–#422 (24 of 121).
- Closed issue bodies #298, #416, #425.

**Read in part:** listed in section 9.

**Keyword-searched only:** the other 97 open bodies and nine closed bodies.

## 2. Count and taxonomy re-derivation

### C-01. 56 minus 2 equals 54 reproduces

- `I/inventory/callables.md` has C01–C27: 16 untracked, 11 umbrella.
- `I/inventory/values.md` has 27 rows: 7 untracked, 20 umbrella.
- `I/inventory/roadmap.md` has R1 (umbrella) and R2 (none).
- Merges: C16+C17 (both untracked) and C26+R1.

The by-area table (25/27/2 and 14/7/1 versus 11/20/1) is consistent with that.

### C-02. The C26+R1 merge silently relabelled an untracked row

- `I/inventory/callables.md:50` classes C26 as "Untracked".
- `I/inventory/residual-items.json:583–591` keeps only R1's coverage text and labels G53 "Umbrella-only".
- #33 I12 literally reads "local use clauses are untracked". By the report's own definition (`I/inventory/report.md:38–41`), that is a statement of absence, not an umbrella.

Applying the inventory's own definitions gives 23/31, not 22/32.

### C-03. The 22/32 split follows no single rule

The project has its own construct taxonomy in `W/rosetta/assess.js:18–88`. Mapping each row to its broad identifier and that identifier's generated stage exposes these inconsistencies:

| Rows | Inventory label | Project taxonomy says |
| --- | --- | --- |
| G28 `abs` | Umbrella #11 | `integer-division` includes `abs` (`assess.js:32`, `W/roadmap.md:929–930`); Stage 6 has no open issue |
| G29 `**` | Umbrella #11 | `exponentiation` is Stage 29; the inventory's own `I/inventory/roadmap.json` lists it as having no issue |
| G46 array slices | Umbrella #12 | `unconstrained-arrays` covers slices (`assess.js:50`); Stage 17 has no open issue |
| G52 `exit` | Umbrella #11 | `while-loops` is "while loops and loops with exit when" (`assess.js:64`); Stage 7 has no open issue |
| G22 vs G23 | Umbrella vs None | Both are package rows whose base area has a stage issue; they are treated oppositely |
| G24 vs G15 | None vs Umbrella | Both are procedure-only rows under #11's "procedures" |
| G12 vs G02–G06, G16 | Umbrella vs None | All are mixed function/other rows; the function half decides the label only for some |

Sensitivity under consistent rules:

| Rule | No coverage | Umbrella |
| --- | --- | --- |
| Published | 22 | 32 |
| Own definitions, G53 corrected | 23 | 31 |
| Any touched construct area has an open stage issue | 19 | 35 |
| Every touched area has an open stage issue | 36 | 18 |
| Open issue names the form as an explicit question | 41 | 13 |

The 13 rows named as explicit questions are G07, G10 (String parameters only), G11, G13, G14, G26, G27, G31, G39, G41, G42, G43 and G51.

About 12 rows have no mention in any open body: G01, G17–G21, G23, G32, G34, G37, G38, G54.

**Robust statement for the owner:** 0 of 54 have dedicated coverage; about a dozen have no mention anywhere; about a dozen are named admission questions in #11, #12 or #395; the remaining thirty or so are area-level or mention-level.

### C-04. How the umbrellas are used

- 29 of the 32 umbrella rows hang on #11 and #12: 10 on #11 alone, 17 on #12 alone, and G11 and G14 on both.
- #395 carries 2 (G08, G10); #33 carries 1 (G53).
- #11 has five one-sentence questions; #12 has one. Both bodies are pinned to the 2026-10-25 render (C-08).

### C-05. "121 open issues" overstates the relevant corpus

I recounted the index and labels: 79 findings, 31 work packages, 8 follow-ups, 3 stages.

- 93 of the 121 (73 findings and 20 work packages) sit in the Unbounded programs milestone, deferred since 2026-10-24.
- Only nine issues carry language features: #11, #12, #395, #417–#421 and #422. #92 and #93 add capacity.
- There are no open `type: decision` issues.

Absence of feature tickets is the designed state: `W/docs/planning.md:207–209` says to create stage issues "for the next few stages only".

### C-06. The 40 future-stage count is correct but conflates two things

`W/rosetta/progression.md:19` gives 44 stages. Stage 1 is the baseline; #11, #12 and #395 hold Stages 2–4. That leaves 40.

Those 40 are not all untouched families:
- Six are partially delivered broad identifiers: Stages 5, 6, 8, 9, 10 and 28. Most of the published "no coverage" rows live there.
- 34 are untouched.

The open stage issues now sit where the least remains. Stages 2–4 hold 27 assessed tasks (1 + 11 + 15). The six unticketed partially delivered stages hold 365 (17 + 59 + 129 + 46 + 101 + 13). Owner-selected milestones overtook the generated order.

### C-07. "54" is a grouping artifact

- **Over-split.** At least 18 rows declare internal splits: G03, G06, G08, G10, G11, G15, G16, G19, G22, G23, G24, G31, G42, G44, G48, G52, G53, G54.
- **Under-grouped.** Four rows are one Boolean-array parity family (G39, G40, G25, G49); four more are one Main-local/package parity family (G02, G05, G16, G17).
- **Row size varies by orders of magnitude.** Compare G06 with G20.
- **Under-inclusive.** See section 5.

A defensible framing: 13 partially delivered broad identifiers across 9 generated stages; about ten coherent packages; 54 rows at one chosen granularity.

### C-08. Existing closure obligations

- **Oracle item 19 is met for nearly every row.** Purposes are documented in `language.md`. Two exceptions are in N-COVERAGE-10.
- **`W/docs/planning.md:211–216` is half met.** It requires the partial-admission mapping "in the roadmap and stage issue" with remaining forms explicit. The roadmap half is done. The stage-issue bodies lag:
  - #11 (updated 2026-11-15) still lists three samples, including the delivered Return multiple values and Named parameters, and says #226 is "In progress". The current Stage 2 has one sample (`progression.md:123–137`).
  - #12 (updated 2026-10-31) lists 15 samples; the current Stage 3 has 11 (`progression.md:139–159`).
  - #395 is current and needs no refresh, contrary to repair item 2 in the inventory report.
- **`W/roadmap.md:1386–1393` is over-read.** That section is the completion criteria of the owner's 2026-10-12 consolidation (`W/docs/session-memory.md:5087–5110`, `W/docs/roadmap-history.md:245–275`). Its trigger is "while the area is called closed". No post-consolidation area is called closed; the roadmap says each broad identifier remains unsupported. The rule is not breached and does not create a per-row ticket duty.
- **A residual register already exists in three places.**
  - Roughly 70 `false` capability flags with `scope_purpose` in `cat` (for example `cat:44–53, 62, 649–655, 966–970, 1434–1437`).
  - "Remain outside" sentences in the assessor rubric (`W/rosetta/assess.js:132–150`).
  - `ADMISSION` entries for precise identifiers (`W/rosetta/refresh.py:378–380`). The broad entries at `refresh.py:400–439` are still the original one-liners.

### C-09. Wording that implies unselected commitments

- Three labels are used for one class: "Untracked", "No open feature coverage" and "No scoped feature coverage".
- "Residual", "lack a scoped open follow-up", "repair" and "should precede another broad feature-selection decision" (`I/inventory/report.md:193`) read as owed work and a de facto reordering ahead of #417.
- The owner's 2026-11-22 priority stands (`W/roadmap.md:72–152`).

Neutral labels would be: "explicit current exclusion, no issue by policy", "exclusion under an open stage issue", and a disposition of deliberate, direction or candidate.

### C-10. Inventory quality nits

- `I/inventory/values.md:36` attributes an `others` mention to #395. The #395 body has none. The mention is in open #396 (a probe refusal) and closed #297 and #400.
- G16's merged notes contradict themselves ("Separate from C17's…", `I/inventory/residual-items.json:180`).
- `I/inventory/callables.md:9` still says "26".
- The "separate inventory reviewer confirmed" claim (`I/inventory/report.md:29–30`) has no artifact in the packet.
- Two subreports defer items to a "library-admission" or "external-boundary" audit (`values.md:28, 95`; `callables.md:49, 87`). No such thread is among the three.

## 3. Disposition and mapping table

G53 and G54 are my primary dispositions. For G01–G52 the last column is an advisory coverage view; other specialists own those.

Legend for "Mine":
- **Q**: named as a question in an open stage issue.
- **A**: area-only under an open stage issue.
- **M**: mentioned only as an exclusion, an untracked note or a probe refusal.
- **Z**: no open-issue mention, and the stage has no open issue.
- **mix**: spans areas with different status.

Inventory label: N = no scoped coverage, U = umbrella-only.

### Callables and packages

| ID | Verified source | Open-issue reality | Inv → Mine | Coverage view |
| --- | --- | --- | --- | --- |
| G01 | L598–602; also 565–570, 709–711, 838–840 | `functions` is Stage 8 with no issue; #11 names procedures only | N → Z | Keep; own package WP-A; top priority. The report's link to L565 is the return rule; L598 is the call rule |
| G02 | L552, 683 | Function half Z; procedure half A (#11) | N → mix | Merge into WP-C. Already admitted for package routines (N-COVERAGE-06) |
| G03 | L565–570, 681–683 | mix | N → mix | Split function early return from procedure `return;`; WP-D |
| G04 | L537, 648, 817–819, 905 | mix | N → mix | Keep, low; WP-E3 |
| G05 | L537–542, 648–649 vs 820–821 | mix | N → mix | Merge into WP-C. The procedure half needs callables B09 (L649), outside the 54. A closed zero-formal function is a constant without G16 |
| G06 | L527, 537, 544–547, 640 | mix | N → mix | Split; resource-coupled (7-byte minimum formal). Treat consistently with multi-name object declarations (L274), filed as deliberate; WP-E3 |
| G07 | L556, 578–581, 653 | #11 "type and subtype declarations" | U → Q/A | Keep, low; WP-E2 |
| G08 | L549–563, 681–683 | #395 names String parameters, not locals; Character Z | U → A/M, weak | Split Character from String; WP-I |
| G09 | L556, 653, 1114–1115 | #12 area | U → A | Keep; WP-G |
| G10 | L529, 541, 652 | #395 lists "String/array parameters" and asks whether buffers may be passed; Character and results Z | U → Q in part | Split; hidden prerequisite N-COVERAGE-05; WP-I |
| G11 | L652–654, 1096–1097 | #11 "parameter modes", #12 | U → Q/A | Keep; WP-G |
| G12 | L541, 652–654 | Functions Z plus #12 A | U → mix | Keep; depends on G44 as result consumer, a dependency the inventory omits; WP-G |
| G13 | L603–608, 703–705 | #12 "aggregates" | U → Q | Keep, low; WP-G |
| G14 | L706–711 | #11 "parameter modes" | U → Q/A | Keep, low; WP-G |
| G15 | L658–677, 844–847 | #11 procedures | U → A | Keep; WP-D. The record calls the rule "temporary" (`W/docs/scalar-procedures.md:162`) |
| G16 | L552, 572–574, 869–873 | mix | N → mix | Split read-only Main values, package constants and writes; WP-C |
| G17 | L869–872; cat:62 | `packages` is Stage 28 with no issue. Interacts with #419 ("caller analysis through #416 package calls") | N → Z | Keep; WP-C |
| G18 | L826–827; cat:50 | Z | N → Z | Keep; WP-J |
| G19 | L808–809; cat:29 | Z; interacts with #418 and #421 on elaboration | N → Z | Keep; WP-J |
| G20 | L738–743, 877; cat:51 | Z in bodies. "Whole-program unit/resource bounds" is a named remaining decision of milestone 28 (`W/roadmap.md:127–131`; plan lines 130–134) | N → Z/M | Keep; decide inside #421 planning; WP-J |
| G21 | L811–814; cat:58–59 | Z | N → Z | Keep, small; WP-J |
| G22 | L876, 817–819; cat:47 | Packages Z plus #12 A | U → mix | Split interface from state; WP-J. Label is inconsistent with G23 |
| G23 | L876; cat:48 | Z | N → Z | Split; WP-J |
| G24 | L572–574, 681–683, 878; cat:46 | Main-local half is under #11 procedures; the assessor rubric assumes procedures do I/O (`assess.js:128`). Package and task output is a named question in #421 ("safe output ownership") and plan lines 111–114 | N → mix | Split three ways; output-only Main-local procedures are top priority and need callables B09; WP-B |
| G25 | L528–541, 1035 | #12 area | U → A | Merge into WP-H; depends on G39 |

### Values, arrays, Strings and loops

| ID | Verified source | Open-issue reality | Inv → Mine | Coverage view |
| --- | --- | --- | --- | --- |
| G26 | L313–320; cat:966 | #11 "subtype declarations" | U → Q | Keep, low; WP-E2 |
| G27 | L319–320, 353–357; cat:968 | #11 names "conversions" | U → Q | Keep; WP-E2. The best-covered row |
| G28 | L387–388, 425–428 | See C-03 | U → Z | Keep; WP-E1; relabel |
| G29 | L387–388 | See C-03 | U → Z | Keep, low; WP-E1; relabel |
| G30 | L359–379 | #11 "operators" | U → A | Keep; high usability; WP-E1. Touches the precedence and association guards (#314 history) |
| G31 | L319–320, 481–482, 1309–1314; cat:1281–1282 | #11 'Image question | U → Q | Split by prefix kind; WP-I |
| G32 | L1599–1600; cat:747 | `booleans` is Stage 5 with no issue | N → Z | Candidate deliberate limit; negligible use |
| G33 | L928–932 | #396 records a `Character'Pos` probe refusal; a lookup-table workaround is recorded (`W/docs/bounded-string-building-samples.md:431`) | N → M | Keep, medium-low; WP-I |
| G34 | L944–945, 977; cat:1435 | Z | N → Z | Keep; WP-I |
| G35 | L947–954, 1348–1349; cat:1491 | #395 names it only as an excluded boundary | N → M | Keep, larger; WP-I |
| G36 | L969–977; cat:1505 | At most #395's exclusion list | N → M/Z | Keep, low; WP-I |
| G37 | L1595–1596 | Z; own generated Stage 27 | N → Z | Horizon; already one of the 40 |
| G38 | L1590–1597, 1648–1668; cat:571–589 | Z; #93 only widens the literal range | N → Z | Keep, low; largely subsumed by N-COVERAGE-01 |
| G39 | L1035–1037, 1148–1153; cat:649 | #12 "array types" | U → Q | Merge into WP-H |
| G40 | L1124–1128, 1189–1193; cat:654, 1059 | #12 area | U → A | Merge into WP-H |
| G41 | L1035–1037; cat:1032, 1089 | #12 "array types" | U → Q | Keep, low; WP-F |
| G42 | L1039–1047, 1155–1157; cat:651, 1090 | #12 "aggregates"; #396 records a measured `others` refusal | U → Q+M | Split; `others` first. Measured driver at `bounded-string-building-samples.md:437`. Needs a change to the explicit-cell charge (L1056–1063); WP-F |
| G43 | L1010–1015, 1065–1069; cat:669, 1116 | #12 "index forms" | U → Q | Keep; WP-F |
| G44 | L1000–1005, 1110–1115 | #12 area; `W/roadmap.md:845–847` assigns whole-array operations to #12 | U → A | Keep; WP-F; prerequisite of G12 |
| G45 | L1110–1113 | Same | U → A | Keep, low; WP-F |
| G46 | L1110–1113 | See C-03 | U → Z | Horizon |
| G47 | L1110–1113 | #12 lists the task, now delivered at Stage 1 with loops (`progression.md:107`) | U → A, stale driver | Horizon; no remaining driver |
| G48 | L1272–1277, 1302–1305; cat:1317–1318 | #12 area; `W/roadmap.md:815–817` | U → A | Split read-only iteration from element writes; WP-H |
| G49 | L1189–1195; cat:655 | #12 area; `W/roadmap.md:543–545` | U → A | Merge into WP-H |
| G50 | L1272–1273 | #12 area plus functions Z | U → mix | Keep, small; WP-G |
| G51 | L480–482, 1199–1203 | #11 "for-loop forms" | U → Q | Keep, very low; WP-H. Character-range loops are the more useful sibling and have no row |
| G52 | L1222–1223; cat:1366 | See C-03 | U → Z | Keep; WP-D; relabel |

### Visibility and existing input API (primary)

| ID | Verified source | Open-issue reality | Inv → Mine | Disposition |
| --- | --- | --- | --- | --- |
| G53 | L184–191, 861–862, 867–869; cat:42, 44, 106, 222 | #33 I12 only, and only for local `use`; application-package `use P` has no mention | U → M + Z | **Split** (section 4) |
| G54 | L288–292, 1672–1679; cat:178, 228–245 | None; explicitly recorded as retained direction | N → recorded deliberate/direction | **Deliberate-limit decision, already recorded**; remove from the count (section 4) |

No assigned ID is unreviewed. For G01–G52 I verified the rule lines and the issue mapping, not the design feasibility.

## 4. Primary dispositions: G53 and G54

### G53: split

**G53a: context `use P` for the application package.** Keep as a low-priority candidate inside WP-J.

```ada
with Silver_IO; with Counter; use Counter;   -- excluded by L861-862
procedure Main is
   pragma SPARK_Mode (On);
   X : Integer := 0;
begin
   Increment; X := Read;   -- today: Counter.Increment; X := Counter.Read;
   Silver_IO.Put_Line (Integer'Image (X));
end Main;
```

- Impact is verbosity only.
- Inherited Ada semantics matter: a used package exporting `Put` would overload the use-visible `Silver_IO.Put`. Admission therefore needs either a subtractive homograph rule or overload resolution (callables B05).
- Milestone 28 will add package-declared protected objects and tasks, so the name rules are best revisited there.

**G53b: local `use` inside Main, `use type`, renamings and package-name hiding.** Deliberate-limit decision.

- A `use Silver_IO;` declaration inside Main is excluded by L184–186, but the context-clause form is already admitted. Nothing is inexpressible.
- `use type` has no use until user-defined types exist.
- The right home already exists: the open checkbox #33 I12. It originated in `W/docs/reviews/review-e2c4fc2.md:418–434` and `W/docs/reviews/review-343c2f8.md:518–522, 626`.
- Action: tick it with "deliberately left as is; no expansion planned". No new ticket.

**Label correction:** not umbrella-only (C-02).

### G54: deliberate limit, already recorded

- The first consolidation closed "Existing argument operations" with the restriction retained: "The immutable argument initializer remains first and unique; new positional-argument APIs are a separate capability" (`W/docs/roadmap-history.md:275, 285–287`).
- The owner entry of 2026-10-12 put broader argument APIs outside that consolidation (`W/docs/session-memory.md:5101–5103`).
- `W/roadmap.md:1330–1334` calls broader API placement "direction rather than follow-ups"; `:1461` repeats it.

User value is close to nil:
- Repeated calls return the same argument-vector value.
- A non-first placement or a named-constant default is inexpressible only stylistically.

Actions:
- Fold any change into a future `more-arguments` plan (Stage 26).
- Note the overlap with G24: input queries inside procedures appear in both rows.

Two small documentation points, neither a behaviour claim:
- L291 says "in this milestone", a dangling temporal qualifier in the current-language specification.
- I found no purpose sentence for the first/unique/literal-default rule at L288–292, L1672–1679 or `cat:228–245` (which has no `scope_purpose` key). My search of the related records was not exhaustive.

## 5. Enrichment candidates

**N-COVERAGE-01: String bounds and length as scalar atoms and loop ranges.**
- Forms: `S'First`, `S'Last`, `S'Length`, `S'Range` on fixed-bound Strings.
- Evidence: the scalar grammar admits only Integer-array queries (L359–362, 1120–1128). `'Length` exists only inside length predicates (L1572–1597; `cat:571–589`).
- Impact: admitted samples hard-code `1 .. 3` and `7 - Index` (`W/samples/rosetta_reverse_a_string.adb:8–11`, `W/samples/rosetta_palindrome_detection.adb:8–9, 19–20`). `for I in Text'Range` is rejected.
- Mapping: no row. The nearest are G38 and G40. Broad `string-indexing` is Stage 10 with no issue.
- Dependencies: bounds are known at elaboration (L947–948) but are not Ada-static for String objects, so they would be nonstatic exact atoms. Input-dependent Strings need G35.
- Confidence: high that it is excluded and unrowed; medium on priority.

**N-COVERAGE-02: scalar subtype attributes and subtype-mark ranges.**
- Forms: `Small'First`, `Small'Last`, `Integer'First`, `Integer'Last`, `for I in Small loop`.
- Evidence: L319–320 excludes "subtype attributes, including `S'Image`"; L353–354 says a subtype name is never "an iterable or an expression operand"; `cat:965, 969`.
- The inventory split that sentence into G26, G27 and G31 and dropped the rest.
- Impact: overflow guards need the literal `2147483647`.
- Mapping: #11 at area level.
- Confidence: high.

**N-COVERAGE-03: Character direct output, and the unrun library thread.**
- Evidence: L944–945; `cat:1437` (`"direct_output": false`); `W/docs/bounded-string-characters.md:81–83`.
- Two subreports defer this to an audit that was never run (C-10).
- Workaround today: a one-cell String buffer with an indexed write.
- Dependencies: a verified Silver-owned library operation under Oracle items 20, 21 and 24, or G34 as a language-level substitute.
- Confidence: high on the gap; medium on value.

**N-COVERAGE-04: predefined `Natural` and `Positive` marks.**
- Evidence: `integer_subtype_mark ::= "Integer" | earlier_named_integer_subtype` (L263–271). The only other mention is the package-identity exclusion list (L749).
- This is an implicit exclusion, which is why exclusion-sentence scanning missed it.
- Workaround: declare your own subtype.
- Confidence: medium-high (grammar reading only).

**N-COVERAGE-05: constrained String subtype marks, index constraints and aggregate initialization.**
- This is the hidden prerequisite of the "fixed-bound String" halves of G08, G10 and G23.
- Evidence: Ada formals take a `subtype_mark` (`W/references/ada/2022/RM-6-1.html`), the same rule `callables.md` invokes for inline ranges. The grammar has no `String (L .. H)` form (L260).
- Without it, a String parameter is unconstrained and needs G35-class symbolic bounds plus N-COVERAGE-01.
- Impact: buffers are sized by typing padding in a literal (`W/samples/rosetta_string_append.adb:4`).
- Mapping: #395's plan question on passing buffers.
- Confidence: medium-high.

**N-COVERAGE-06: missing parity metadata; two callable dialects.**
- Package routines already admit what G02, G05 and G16 request for Main-local routines:
  - `cat:35`: "bind incoming formals and captured state before ordered scalar locals".
  - L834–835.
  - `W/tests/test_library_packages.py:292–297` asserts that a local initializer reading package state compiles and runs.
  - Zero-formal routines at L820–821.
- The reason the old frame was not upgraded is recorded at `W/docs/bounded-library-packages.md:66–76`.
- Conversely, package routines lack the array `in` formals that Main-local routines have (L817–819).
- Impact: an author must choose between a routine that reads state and one that takes an array. Neither can print.
- Suggestion: a parity matrix across fragments is a more reliable residual detector than prose scanning. This lowers the cost and risk estimate for WP-C.
- Confidence: high.

**N-COVERAGE-07: demand metadata.**
- The only recorded empirical probe is in the #396 body and `W/docs/bounded-string-building-samples.md:427–461`. I cite it; I did not rerun it.
- It lists four refusal causes: `Character'Pos` (G33, workaround recorded), `others` aggregates (G42), String-array components (no row), and wide-integer arithmetic (no row).
- #395's table ranks `while-loops` (725 candidates) far above most of the 54.
- The 54 is an adjacency list, not a demand list. A driver column from existing records would fix that.
- Confidence: medium (small sample).

**N-COVERAGE-08: stale Stage 2 and 3 assessments.**
- The remnant pages are dated 2026-10-15.
- At least three look writable in today's language (statically reasoned, unexecuted):
  - Variable declaration reset: constant array, `S'Range` loop, comparison, Image.
  - Segmentation fault protection: guard refinement against static `A'First` and `A'Last`.
  - Law of cosines triples, the only Stage 2 task: about 28 of the 63 operators.
- If a probe confirms, these are sample-only gains and #11's generated stage empties.
- Precedent: the targeted reconciliation #225. Duty: `W/docs/planning.md:222–225`.
- Confidence: medium.

**N-COVERAGE-09: procedures that print are missing from the surprise list.**
- `procedure Show (N : in Integer)` that calls `Put_Line` is rejected twice: no writable formal (L649) and a closed frame (L681–682).
- A remaining Stage 3 driver assumes exactly this (`W/rosetta/l/leonardo-numbers/silver.md:9`).
- The inventory's list at `I/inventory/report.md:122–130` omits it.
- Confidence: high.

**N-COVERAGE-10: low-severity documentation items. Neither is a demonstrated failure.**
- L542–544 and L651–656 present "inline [formal] range constraints" as a Silver scope restriction and "not Ada rules". Ada's parameter syntax requires a subtype mark. `I/inventory/callables.md:74` found this; the consolidated report dropped it.
- The dangling "in this milestone" at L291 (section 4).

Also outside #92 and #93 as written: two newer resource limits, the nested-`xor` rule (L1615–1621) and the 2048 per-type cardinality (L1029–1034). `values.md` notes this; the report's exclusion bullet glosses over it.

## 6. Smallest reliable follow-up

Hierarchy: specification and catalogue → one audit record → roadmap rows → at most one decision issue → issues only on selection.

1. **Record the reconciled audit once**, as a dated `docs/` record in the pattern of `W/docs/restrictions-capacity.md`, which already has a restriction / classification / disposition table. Suggested columns: G-ID, rule lines, catalogue flag, purpose class, broad identifier and stage, disposition (deliberate, direction or candidate package).
2. **Add one short roadmap table** of at most about ten candidate packages with their G-IDs, marked proposed and unselected, plus the deliberate-limit list. The 2026-10-12 consolidation table is the precedent.
3. **Open one `type: decision` issue** for the owner questions in section 8. The label exists and none is open. `W/AGENTS.md:6–7` makes it visible at every session start.
4. **Execute the existing stage-issue duty.**
   - Refresh the #11 and #12 bodies from the current render.
   - Optionally run the targeted reconciliation in N-COVERAGE-08 first.
   - Extend the broad `ADMISSION` one-liners (`W/rosetta/refresh.py:400–439`) to list remaining forms, so the regenerated stage text carries them.
5. **Housekeeping.**
   - Tick #33 I12 with the G53b disposition.
   - Decide #396: it is an open work package whose work the owner stopped on 2026-11-20 (`W/docs/session-memory.md:429–441`), and its body predates that.
6. **Delivery checklist line, not a gate.** Each new catalogue `false` flag or "remain outside" sentence gets one disposition word in the capability record.

This replaces repair item 3 in the inventory, which is largely redundant with `W/docs/planning.md:211–225` and risks becoming a ticket-per-residual rule.

Issues are created only for the selected batch and one provisional successor (`W/docs/planning.md:119–122`). There are no per-row tickets.

Only items 3–5 need to precede the next selection.

## 7. Proposed work packages

These are planning hypotheses. None is authorized, and the 2026-11-22 Ravenscar order is unchanged. Every G-ID appears exactly once.

| Package | Covers | Notes |
| --- | --- | --- |
| WP-A Expression-level calls | G01 | State the boundary with #417 protected function calls |
| WP-B Procedures with effects | G24 | Output-only Main-local first, with callables B09; then Reject and input queries; package and task output stays with #421 |
| WP-C Main-local/package routine parity, read-only | G02, G05, G16, G17 | Precedent in the package model; G17 interacts with #419 caller sets |
| WP-D Control-flow exits | G03, G52, G15 | Function early return and `exit` first; procedure return plus G15 later |
| WP-E1 Expressions | G30, G28, G29 | |
| WP-E2 Subtypes | G26, G27, G07 | Plus N-COVERAGE-02 and -04 |
| WP-E3 Signature conveniences | G04, G06 | Low priority |
| WP-F Array values | G42, G44, G45, G43, G41 | G46 and G47 are parked here but belong to the horizon |
| WP-G Arrays across calls | G11, G12, G09, G13, G14, G50 | G12 needs G44 |
| WP-H Boolean-array parity and iteration | G39, G40, G25, G49, G48, G51 | |
| WP-I Text | G34, G33, G31, G35, G36, G38, G08, G10 | Plus N-COVERAGE-01, -03, -05; G37 belongs to the horizon |
| WP-J Package growth | G18, G21, G19, G20, G22, G23, G53a | G20 and G19 interact with #421 and #418 |
| Deliberate-limit decisions | G53b, G54, G32 (candidate) | |

**Top priorities for everyday composability (advisory):**
1. WP-A.
2. WP-B, output-only.
3. WP-C.
4. G30.
5. G42 `others` and G44.
6. G03 and G52.
7. N-COVERAGE-01 and G34.

**Trigger watch:** WP-A and WP-E1 increase operator density under the 63-operator and 4096-byte caps, which is #92's recorded trigger.

**Ordering cost:** by Oracle item 12, each sequential feature added before tasking enlarges the #417–#421 composition surface, and each added after must be proved against tasking. Either order needs the excluded compositions stated.

## 8. Questions and uncertainties

**Q1. Tracking granularity.**
- (a) Audit record plus roadmap rows, issues only on selection. This is current policy and my recommendation.
- (b) About ten Backlog package issues.
- (c) Per-row issues.
- Blocks any filing.

**Q2. Order relative to #417–#421.**
- (a) Keep the Ravenscar order and record the composition boundaries.
- (b) Interleave a small sequential batch (WP-A plus WP-B output) before #417.
- (c) A second consolidation in the style of 2026-10-12.
- Blocks next-unit selection and shapes #417 and #421 (protected-function calls in expressions; output ownership).

**Q3.** Confirm "no expansion planned" for G53b, G54 and optionally G32.

**Q4.** Authorize the targeted reconciliation of the 12 Stage 2 and 3 remnant tasks.

**Q5.** Disposition of #396.

**Uncertainties:**
- Whether package-routine local initializers may read formals. The catalogue and L834–835 say they are bound first; the test I read exercises only a captured-state read.
- N-COVERAGE-04 and -08 rest on grammar and rule reading alone.
- The issue snapshot has no comments or board fields, so handoff comments that record mappings on #11 or #12 may exist unseen. "Body stale" is verified; "issue stale" is not.

## 9. Coverage limitations and evidence classes

**Inspected directly:** everything listed under "Read in full" in section 1, plus these ranges:
- `W/docs/roadmap-history.md:245–444`
- `W/docs/session-memory.md:1–35, 172–232, 429–442, 1919–1937, 4475–4493, 5087–5127`
- `W/docs/scalar-functions.md:1–180`
- `W/docs/bounded-library-packages.md:1–150`
- `W/docs/named-array-parameters.md:18–107`
- `W/docs/scalar-procedures.md:140–199`
- `W/docs/named-scalar-arguments.md:14–43`
- `W/docs/bounded-string-characters.md:20–109`
- `W/docs/bounded-string-building-samples.md:415–461`
- `W/docs/restrictions-capacity.md:1–110`
- `W/docs/reviews/review-e2c4fc2.md:380–454` and `W/docs/reviews/review-343c2f8.md:505–534`
- Selected ranges of `W/catalogue/silver.json`, plus a search of all its `false` flags
- `W/rosetta/assess.js:1–190`, `W/rosetta/refresh.py:377–446`, `W/rosetta/progression.md:1–300` and the stage heads
- Four `silver.md` task pages, four samples, and `W/tests/test_library_packages.py:268–372`

**Keyword-searched, not read in full:**
- Open #88–#91, #94, #119, #122–#219, #373, #381, #382, #432, #433, #435.
- Closed #260, #264, #286, #291, #297, #370, #392, #400, #410.

**Cited, not validated:**
- All probe, proof and test results recorded in repository documents.
- The inventory's independent-reviewer confirmation.

**Not available:**
- Issue comments and board Status, Stage and Constructs fields.
- Pull request bodies.

**Deliberately not read:**
- `I/prompt.md`, the other role prompts and the lead prompts.

**Not done:** any execution; any design-feasibility review of G01–G52 beyond rule and issue verification.

**Settings:** selected as Fable 5.2 at Max effort per the launcher. I have no runtime telemetry, cost or elapsed data.
