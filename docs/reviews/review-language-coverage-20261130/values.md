# Values specialist review: G26–G52 at frozen `53240e2e60`

Path roots (every `W/` and `I/` path below is absolute under these):
- `W` = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/worktree`
- `I` = `/home/canto/src/github.com/berkeleynerd/silver/tmp/claude-planning-gap-review-20261130/inputs`
- `L` = `W/language.md`, `Cat` = `W/catalogue/silver.json`

Reviewer: Claude Fable 5.2 as selected by the launcher. Effort setting, tokens, cost and elapsed time are not observable from inside this session and are not reported. Read, Glob and Grep only; nothing was executed.

## 1. Verdict and coverage

**The 27 rows are accurate as a list of current exclusions, but they are not a reliable count, coverage split or priority basis.**

- **Factual accuracy:** all 27 rows' `language.md` citations match the frozen text, and every capability-record and roadmap range cited by those rows matched.
- **Not a count:**
  - one row cannot work for today's array types under Ada's own rules (G47);
  - one depends on unconstrained arrays for most of its value (G46);
  - one is trivia with no driver (G32);
  - one already has a recorded planning disposition (G33);
  - six have a weak or wrong ticket mapping (G28, G29, G36, G46, G47, G52).
- **Uneven granularity:** G48/G49/G50 are three rows for one loop form, while G30, G31 and G42 each bundle forms of very different value and cost.
- **Omissions:** at least five comparable everyday gaps are missing (N-VALUES-01 to -05). Two of them (String bounds as values; `Natural`/`Positive`) I judge more useful than most listed rows.
- **Correctness:** I found no evidence of a soundness or acceptance mismatch in already-admitted programs within this scope.

Coverage: all of G26–G52 reviewed; none left unreviewed. Peer-owned rows (G01–G25, G53, G54) were read only for cross-references.

## 2. Disposition table

Tracking column: open issue numbers were read in full (`I/issues/11.json`, `12.json`, `395.json`, `92.json`, `93.json`). "Stage N" means a generated Rosetta stage in `W/rosetta/progression.md` with no issue, which is by design under `W/docs/planning.md:201–209`.

| ID | Disposition | Verified evidence | Actual tracking | Why, narrower scope, dependencies |
| --- | --- | --- | --- | --- |
| G26 | Keep; merge with N-VALUES-02 as "subtype surface" | L:271, 313–320, 1751; Cat:966; `W/docs/named-integer-subtypes.md:15–21` | #11 (ranged-subtypes question) | `subtype T is S [range L .. U];` is Ada-legal. Narrow form: static, nonempty, within parent, same type identity, so no new check class. Low value alone. |
| G27 | Broader research; defer with distinct integer types | L:319–320, 353–357; Cat:968, 1193 | #11 names conversions; Stage 39 | With only Integer subtypes, `S (X)` adds nothing over the existing assignment range check. Record as explicit not-now. |
| G28 | Keep (small) | L:387–388, 427–428; `W/roadmap.md:929–930`; `W/rosetta/assess.js:31–32` | Named residual of broad `integer-division` (Stage 6, 59 samples), not really #11 | `(abs E)` fits the existing unary-group shape. Reject intervals containing `Integer'First`; existing overflow-check class. Batch with G30. |
| G29 | Keep, research first; split off static exponent | L:387–388; `assess.js:33`; `W/rosetta/progression.md:1848–1854` | Its own Stage 29; #11 only via "operators" | Right operand is `Natural` (range check); `**` binds tighter than unary minus and does not associate. Automatic discharge of power obligations is unverified and needs producer discovery. Not #92's numeral exponent. |
| G30 | Keep; split in three (see section 3) | L:359–380; `W/src/silver_scalar_expressions.ads:130–131`, `.adb:415–439`; Cat:1155–1163; `W/docs/for-loops-integers.md:55–60` | #11 "operators" only | (a) and (b) are safe now; (c) needs an owner decision on reassociation. |
| G31 | Keep; split | L:319–320, 481–482, 1309–1315; Cat:1253–1285; `W/references/ada/2022/RM-4-10.html:267–271` | #11 ('Image of scalars), the strongest umbrella match | (a) `S'Image (X)` and Ada 2022 `X'Image` on Integer objects: near, same text as `Integer'Image`, needs producer discovery. (b) Boolean/Character Image: broader, new length models. (c) `Standard.Integer'Image`: no plan. The row omits `X'Image` and trimmed text (N-VALUES-06). |
| G32 | Deliberate-limit decision: record "no expansion planned"; no ticket | L:1599–1604; Cat:727, 747 | None (Stage 5 mentions "operators" generally) | Trivial semantics, no driver found. Counting it among the 22 inflates the count. |
| G33 | Already dispositioned as a convenience; broader | L:928–932; `W/docs/bounded-string-characters.md:33–36`; `W/docs/bounded-string-building-samples.md:431, 461, 527`; `I/issues/400.json` | Stage 9 `characters`; closed #400 recast Pos/Val as "a possible convenience" | Not a hidden gap. Natural follow-on to G35 (digit parsing). `'Val` domain is a policy choice; `W/src/silver_io.ads:18–36` has no printable precondition. |
| G34 | Keep (near); absorb Character output | L:944–945, 977, 1343–1344; Cat:1435–1437; `W/docs/bounded-string-characters.md:81–85`; `W/references/ada/2022/RM-4-5-3.html:46–86` | None | RM 4.5.3(9): a Character operand acts as a one-element String with lower bound 1, so existing bounds rules extend. The operand-typing rule at L:1586–1587 needs restating. |
| G35 | Keep; highest capability value; split | L:947–954, 1348–1349; Cat:1491–1492; `W/docs/bounded-string-characters.md:87–90`; `W/src/silver_arguments.ads:13–19` | Stage 10 `string-indexing`; #395 names it only as an excluded boundary | The only route to inspecting input at all. (a) static positions under a minimum-length path fact; (b) bare index of an `X'Range` loop over the same binding; (c) general symbolic arithmetic is research. Needs N-VALUES-01. |
| G36 | Keep; reclassify as umbrella-only #395; blocked by N-VALUES-05 | L:969–977; Cat:1505, 1533 | #395 lists "arbitrary Image/prefix/slice bulk append" and "conditional nonstatic slices" as exclusions | Guarded bulk append needs nonstatic slice bounds inside an `if`, which L:1365–1373 forbids. Existing length and range check classes. |
| G37 | Broader, unselected | L:1595–1596; `assess.js:56`; `progression.md:1789–1795` | Its own Stage 27 | Predefined operators, no checks, no facts. Little use until String arrays exist. |
| G38 | Keep; merge into N-VALUES-01 | L:1572–1581, 1590–1597, 1648–1668; Cat:571–589; `W/tests/test_command_line_greeting.py:89–92` | None; overlaps #93's length-literal bullet | The valuable part is named static constants as thresholds, in either orientation. |
| G39 | Merge with peer G25 and G40 | L:1035–1037, 1148–1153; Cat:649, 1019; `W/docs/named-array-parameters.md:31, 99` | #12 (array types) | Almost no standalone value; it is a prerequisite for Boolean parameters and Boolean copy/compare. |
| G40 | Keep (small parity item) | L:1124–1128, 1189–1193; Cat:654, 1059, 1072; `W/src/silver_array_bindings.ads:57–59` | #12 loosely | Boolean arrays already share the descriptor metadata. Batch with N-VALUES-01. |
| G41 | Keep, low | L:997–1005, 1035–1037; Cat:650, 1032, 1089 | #12 | `of Integer range L .. H` is Ada-legal, but a one-line named subtype works today. Do only inside another array-declaration change. |
| G42 | Split | L:1039–1047, 1056–1063, 1155–1157; Cat:651, 1090; `W/src/silver_array_bindings.ads:18–20`; `W/samples/rosetta_sieve_of_eratosthenes.adb:5–15` | #12 (aggregates) | (a) `(others => E)`: high value, but the cell pool is source-derived, so an explicit limit must be decided. (b) brackets, mixed or general named forms, extra parentheses: no plan. |
| G43 | Keep | L:1009–1015, 1067–1070, 1170–1172; Cat:669, 1116; contrast L:949, Cat:1486 | #12 (index forms); drivers Hofstadter Q and Sort disjoint sublist in Stage 3 | One nesting level suffices. String subscripts already admit array reads, so the gap is an asymmetry. Workaround is a scalar snapshot. |
| G44 | Keep; name three sub-forms | L:1000–1005, 1110–1113, 1191–1192; Cat:653, 1092; `W/roadmap.md:844–847` | #12 via roadmap text | `B : T := A;` and `B := A;` only make sense for one named type. `A := (aggregate);` also works for anonymous arrays and is not named in the row. |
| G45 | Merge into the G44 package | L:1110–1111, 1191 | #12 via roadmap text | Named types only; Boolean arrays need G39 first. |
| G46 | Broader research | L:1110–1111, 1191–1192, 1303; `assess.js:50`; `progression.md:1237–1243` | Stage 17 `unconstrained-arrays` (which names slices), not #12 | With constrained types only, consumers are slice-to-slice assignment and comparison. |
| G47 | Reject as a near-term item | L:1111, 1192; `W/references/ada/2022/RM-4-5-3.html:58–80`; `W/samples/rosetta_array_concatenation.adb`; `W/roadmap.md:498–501` | #12's sample link is stale; the task is now Stage 1 using copy loops | RM 4.5.3(6),(8): for constrained array definitions, concatenating two whole objects always fails the upper-bound check. Useful only with slices or unconstrained types. |
| G48 | Split | L:1272–1277, 1302–1304; Cat:1317–1318; `W/docs/constant-array-iteration.md:48–50, 54–59` | #12 via roadmap text | (a) read-only iteration over a mutable array whose body does not write that array. (b) writes through the element: defer, because indexed writes alias the element. |
| G49 | Merge with G51; low | L:1190–1191, 1266–1269; Cat:655, 724; `W/roadmap.md:544–545` | #12 via roadmap text | Needs a Boolean scoped binder; an index loop works today. |
| G50 | Keep (good value for cost) | L:560–561, 1272–1273; Cat:1291 | #12 loosely | `in` formals are immutable, so the constant-iterable argument carries over. Gives guard-refinable elements inside callables, which indexed reads are not (L:1091–1092). |
| G51 | Merge with G49; near no-plan | L:481–482, 1199–1203; Cat:728; `W/docs/boolean-objects.md:36–37` | #11 (for-loop forms) | No driver found. |
| G52 | Keep | L:1222–1223; Cat:1366; `assess.js:64`; `progression.md:285–291` | Stage 7 `while-loops` ("loops with exit when") fits better than #11 | Narrow form: `exit;` and `exit when C;` from the innermost loop. Scalar exit flow is already widened; path facts and invalid-input rejection must join at each exit. Shares machinery with peer G03. |

## 3. G30 in detail: parenthesization and reassociation

The blanket claim is accurate. The reader accepts a binary operation only inside its own group, and a bare sign only on a numeral. The only unparenthesized chains today are `&`, same-operator Boolean chains and relational operands.

The documented purpose is association order: `W/docs/for-loops-integers.md:60` says "Grouping preserves the selected evaluation order." That purpose supports a three-way split:

- **(a) Redundant grouping at already delimited positions, and a sign on a name.** Today `A ((I + 1))`, `Integer'Image ((N - 1))` and `(-N)` are required; samples show this throughout. No association question arises.
- **(b) Mixed-precedence chains**, such as `A + B * C`. Ada's grammar fixes the parse.
- **(c) Same-level chains**, such as `A + B + C`. This needs an owner decision:
  - `W/references/ada/2022/RM-4-5.html:99–106` (RM 4.5(13)) lets a compiler reassociate them.
  - `W/references/spark/16.1/docs/lrm/source/names-and-expressions.rst:431–445` says SPARK assumes it does not, and GNAT does not.
  - `W/docs/trusted-boundary.md:1094–1114` accepts the pinned `operator-reassociation` advisory for named compiler units only; "applications … receive no allowance".
  - Admitting (c) therefore means an application report-policy change and extending the GNAT premise to author source.

A decidable rule for (a)+(b) is the complement of the pinned pedantic criterion at `W/references/spark/16.1/docs/ug/en/appendix/portability_issues.rst:98–110`: an operand may be unparenthesized unless it is an operation of the same class as its parent. Whether the pinned producer stays silent for every such form is unverified.

Further points for the lead:
- Unary minus binds looser than multiplying operators, so `-A * B` means `-(A * B)`; the interval rule must follow Ada exactly.
- `W/docs/named-array-parameters.md:226` records a sample written first in "ordinary Ada" and then converted to the fully parenthesized form, which is direct evidence of the friction.
- G30 and peer G01 both rework the same scalar reader and its source proof, so planning them as one batch avoids paying that cost twice.
- The expression grammar already hosts some call-like forms (`Integer'Image`, the validity query, array bounds queries). G01's new work is user-defined calls specifically.

## 4. Is "27 of 54" defensible?

As a triage list, yes. As a count, no.

- **The 22/32 split depends on stage numbering, not planning quality.** A row is "umbrella-only" if its construct falls in a stage that has an issue (#11, #12, #395) and "untracked" if it falls in one of the 40 stages without one. Remapping my 27 rows by actual text gives roughly:
  - 16 named by an open stage issue or its roadmap text;
  - 8 visible only as a generated stage (G28, G29, G33, G35, G37, G46, G47, G52);
  - 3 mentioned nowhere (G32, G34, G38).
  
  The inventory reports 20 and 7 for the same rows.
- **The near/far boundary is inconsistent.** G29, G33, G35 and G37 are whole generated stages (29, 9, 10, 27) counted inside the 54. Case statements, conditional expressions, declare blocks and membership tests (stages 13, 15, 31, 32) are equally adjacent and are left in the uncounted horizon.
- **#11 supplies no driver for its eight rows.** Its one remaining sample (Law of cosines – triples) needs, by its own assessment, only nested loops, a subtype and Image. That appears expressible today; I did not verify it.
- **Regrouped**, my rows come to about seven candidate packages, a handful of explicit no-plan or far dispositions, and the additions in section 6.

## 5. Limits the inventory excluded as policy

Each has a documented purpose, so Oracle item 19 is met. Only one warrants an explicit decision.

| Limit | Purpose text | My disposition |
| --- | --- | --- |
| Stored flags keep no predicate | L:506–511, 1184–1187 | No ticket; record no-plan. |
| No per-cell array facts | L:1082–1092 | No ticket. Mitigated by subtype-bounded components and element binders; G50 extends the latter to callables. |
| No nested `xor` | L:1615–1621 | No ticket. It is a resource policy that #92 does not mention; do not count it as capacity. |
| Constant-array reads in loop bounds | L:1205–1211; `W/docs/reviews/interim-review-0d30841795-20261105.md:221–239` | No ticket; a one-line snapshot works. |
| Guards refine only against Ada-static thresholds | L:441–449; `W/docs/scalar-guard-refinement.md:118–131` | No ticket; possible later research. |
| Dynamic scalar and array bounds | L:335–337, 1035–1037 | Far. Dynamic String indexing is the countable part (G35). |
| **Ada-static slice endpoints inside conditionals** | L:1365–1373 | **Decision candidate: N-VALUES-05.** |

## 6. Enrichment candidates

Examples are statically reasoned from the cited rules and were not executed.

**N-VALUES-01: String bounds and length as Integer values, and `'Range` loops over Strings.**
- Evidence:
  - L:360–363 lists the scalar atoms; none is a String attribute.
  - L:1124–1128 limits query prefixes to Integer arrays.
  - L:1572–1581 admits `'Length` only on the left of a length predicate.
  - `W/tests/test_command_line_greeting.py:89–92` rejects `Name'Last<=4088`.
  - Samples hardcode bounds: `W/samples/rosetta_reverse_a_string.adb:8–11` uses `1 .. 3` and `7 - Index`.
- Impact: `for I in Text'Range loop`, `N := Text'Length;` and `Text (Text'Last)` are all rejected. Slices keep non-1 lower bounds (L:296, 1360–1363) that the author cannot query.
- Mapping: none. G38 is the predicate-side neighbour and G40 the Boolean-array one; #93 is capacity only.
- Dependencies:
  - Staticness must follow RM 4.9(8),(32) (`W/references/ada/2022/RM-4-9.html:74–78, 245–248`): static only for static string constants.
  - Do fixed-bound Strings first.
  - The dynamic case subsumes G38 and enables G35(b).
- Confidence: high that it is unsupported and untracked; medium on cost.

**N-VALUES-02: predefined `Natural`/`Positive`, scalar subtype attributes, and subtype marks as ranges.**
- Evidence:
  - L:271 admits only `Integer` or an earlier named subtype as a mark.
  - L:319–320 excludes "subtype attributes, including `S'Image`"; the inventory picked up only the Image part.
  - L:329–333 leaves no `Integer'Last` among static endpoints.
  - L:353–355 says a subtype is never an iterable.
  - L:997–1005 and 1199–1203 require `L .. H` ranges.
  - L:749 names `Natural` only as a forbidden package identity.
- Impact: `Count : Natural := 0;`, `for I in Index loop`, `array (Index) of Integer` and `Integer'Last` are rejected. The workaround is declaring your own subtype with the literal `2147483647`.
- Mapping: #11's ranged-subtype question at best; not a G row.
- Dependencies: hiding rules, since `Natural` is a legal declared name today; otherwise existing static-bound machinery.
- Confidence: high on the facts; medium on priority.

**N-VALUES-03: explicitly constrained String declarations and fill.**
- Evidence: L:260; `W/docs/bounded-string-building-samples.md:217` ("not a new `String (1 .. C)` buffer declaration"); `W/samples/rosetta_string_append.adb:4` pads a literal by hand.
- Impact: an 80-cell buffer costs an 80-character literal out of a 4,096-byte source budget.
- Mapping: umbrella-only #395 ("declaration of capacity and length"); not a G row.
- Dependencies: shares the `others` reader with G42(a); a static length check on initialization.
- Confidence: high on the facts; medium on value.

**N-VALUES-04: Character output was dropped between subreports.**
- Evidence: L:944–945; Cat:1437; `I/inventory/values.md:28, 95` hands it to "root's other audit", and `I/inventory/roadmap.md` lists only R1 and R2.
- Impact: printing a Character needs a one-cell String and an element write.
- Mapping: none.
- Recommendation: fold into G34's acceptance criteria (`Put ("" & C)`), not a new ticket.
- Confidence: high.

**N-VALUES-05: conditional nonstatic slices need an explicit owner decision.**
- Evidence:
  - L:1365–1373 states the rule.
  - `W/docs/reviews/interim-review-0d30841795-20261105.md:150–171` records the mechanism, a "preferred route, not built", and the observation that mutable and arithmetically spelled endpoints were "not affected".
  - L:983–984 and `rosetta_string_append.adb:19` show samples already working around it.
- Impact: `if Len > 0 then Put_Line (Buffer (1 .. Len)); end if;` is rejected.
- Mapping: named only as an exclusion in #395; the inventory excludes it as policy.
- Dependencies: can only be settled by focused full-build probes, which I could not run; G36's main use waits on it.
- Confidence: high on the facts; low to medium on whether a narrower sound rule exists.

**N-VALUES-06: Integer text without Image's leading blank (cross-dimension).**
- Evidence: L:1309–1315 ("No trimming"); L:1333 requires a named String as slice prefix; L:1395–1396 requires exact initializer length; `W/samples/rosetta_fizzbuzz.adb:13` prints ` 1`.
- Impact: every number prints with a leading space; removing it needs per-digit-count branching.
- Mapping: none. Ownership is ambiguous between a library operation and a language form, so I flag it rather than claim it.
- Confidence: medium.

**N-VALUES-07: arrays of fixed-length Strings, a recorded recommendation with no ticket.**
- Evidence: `W/docs/bounded-string-building-samples.md:432, 527` recommends "a separate feasibility probe for S2 Array length".
- Classification: broader research; ensure it is not lost.
- Confidence: high that it is unrecorded; low priority.

Considered and not proposed, because the workaround is trivial: named numbers, qualified expressions.

## 7. Suggested work packages

These are proposals only. The Ravenscar queue (#417–#421, then #422), the #373 performance children and the capacity deferral stay as the owner set them.

| Package | Covers | Explicitly excluded |
| --- | --- | --- |
| P1 Ordinary scalar expressions | G30(a), G30(b), G28; plan with peer G01 | G30(c) pending decision; G29 |
| P2 Bounds and lengths as values | N-VALUES-01, G40, G38, the attribute part of N-VALUES-02 | Symbolic index arithmetic |
| P3 Array fill and whole-array values | G42(a), G44 (all three sub-forms), G45, G43; G41 if convenient | G42(b), G46, G47 |
| P4 Input text inspection | G35(a), G35(b); later G33 | G35(c) |
| P5 Text composition, under a refreshed #395 | G34 with N-VALUES-04, N-VALUES-03, then G36 after N-VALUES-05 | Resizing, String parameters |
| P6 Loop control and iteration | G52 with peer G03, G50, G48(a); later G49 with G51 | G48(b), while loops |
| P7 Subtype surface | G26, the marks and ranges part of N-VALUES-02 | G27 |

Priorities within my dimension:
1. **P1**: it touches nearly every program and shares its proof cost with G01.
2. **G42(a)**: the sieve sample writes 99 explicit `True`s.
3. **P2**: small, and it mirrors what #410 delivered for Integer arrays.
4. **P4**: the only item here that adds capability rather than convenience, since programs cannot inspect their input today.

Record as no-plan: G32, G42(b), `Standard.Integer'Image`, G47 as stated. Far: G27, dynamic-exponent G29, Boolean/Character Image, G33, G37, G46, G48(b).

## 8. Reconciliation with #11, #12, #395, #92, #93

- **#11**: body is stale (three samples listed, one current). It is a nominal umbrella for G26, G27, G30, G31 and G51 and a poor one for G28, G29 and G52.
- **#12**: body is stale (15 samples listed, 11 current). It gives real drivers for G42 and G43. It does not name slices or concatenation.
- **#395**: already names the exclusions behind G36, N-VALUES-03 and N-VALUES-05. A refresh should list them as named residuals.
- **#92 and #93**: both were last updated 2026-10-24, before arrays, Booleans, callables and packages. Their bodies enumerate only the caps that existed then. The array cell pool, the per-type 2,048 ceiling and the nested-`xor` rule are not covered.
- **To avoid double counting:**
  - G42(a) creates a new explicit cell limit rather than touching #92.
  - If `'Length` becomes a scalar atom (N-VALUES-01, G38), the 0..4096 length-literal context disappears, which overlaps #93's length-literal bullet. One owner should hold it.
  - G29 is unrelated to #92's numeral exponent.

## 9. Questions for the owner

1. **Reassociation (blocks G30(c) only).** May application arithmetic rely on the pinned-GNAT no-reassociation premise, with the advisory accepted in application reports? Or do same-level chains stay excluded with that purpose documented?
2. **Array cell capacity (blocks G42(a)).** What explicit limit replaces the source-derived pool once `others` is admitted, for example at most 2,048 per object and in total?
3. **Conditional slices (blocks G36's main use).** Keep the coarse rule as an explicit no-plan limit, or authorize a focused probe of a narrower rule?
4. **`Character'Val` domain (blocks G33 only).** Printable 32..126, or 0..255?
5. **Counting.** Should rows that are whole generated stages be tracked through the progression, as policy says, or receive issues?

## 10. Coverage limitations

- **Read in full:** `W/oracle.md`, `W/AGENTS.md`, `W/language.md`, `W/development.md`, `W/docs/planning.md`, `W/roadmap.md`, the four inventory reports and `residual-items.json`, `I/issue-index.md`, and issues #4, #6, #11, #12, #33, #92, #93, #395, #398 and closed #400.
- **Grep only:** all snapshot issue bodies for specific constructs; #396, #418 and closed #260, #264, #286, #291, #297 as excerpts. About 110 open issues, mostly Unbounded-programs findings, were not read in full.
- **Capability records:** read in part, at the cited ranges.
- **Not read:** Lean sources. Cost judgments are qualitative.
- **Unverified toolchain behaviour, flagged where used:**
  - how the pinned producer treats `**`, `S'Image` and `X'Image`;
  - whether the reassociation advisory stays silent for every mixed-level form;
  - whether dynamic-bound String indexing avoids the dead-code frontend failures;
  - whether any narrower conditional-slice rule is sound.
- **Citation limits:** closed #310 and #311 are cited through the review record, because their bodies are not in the packet. I did not read the other role prompts or `I/prompt.md`.
