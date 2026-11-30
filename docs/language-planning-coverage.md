# Language planning coverage — November 30, 2026

[#442](https://github.com/berkeleynerd/silver/issues/442) reconciles the residual
language inventory and makes its accounting part of bounded capability closure.
The [owner authorization](session-memory.md#2026-11-30--language-planning-coverage-is-the-current-unit-of-work)
selects planning/documentation and justified Backlog work. This record admits no
new capability and selects no implementation or change to the Ravenscar/Jorvik,
capacity or performance authorizations.

## Inputs and corrected accounting

The [initial audit](evidence/language-planning-coverage-442-20261130/initial-audit/report.md)
and [original rows](evidence/language-planning-coverage-442-20261130/initial-audit/residual-items.json)
describe frozen main `53240e2e603a7b096eab471e6c49a6043cc3aee9` and 121 open
issues. The snapshot is compressed; the sole readable-report presentation change
is its snapshot link, documented in [provenance](evidence/language-planning-coverage-442-20261130/initial-audit/provenance.json).
The [completed external review](reviews/review-language-coverage-20261130/README.md)
retains all four scopes, consolidation, settings, interruption/recovery and
limitations. Its frozen packet predates #442's authorization; the review did not
assess that decision.

There are **54 original G references and 16 consolidated N references**, all
mapped below. These 70 references overlap; they are not 70 independent features.
The original 22 uncovered / 32 umbrella-only split is retired: it mixed area,
mention and scoped-issue coverage. No scoped open increment was identified for
any original row in the frozen snapshot, but several already had deliberate or
broader-direction dispositions. The review's 42 candidate / 7 decision-only /
5 horizon regrouping is retained as its proposal, not a uniquely correct count.
The 40 unticketed generated stages overlap these rows and do not add 40 owed
implementations. No universal enumeration of Ada or demonstrated admitted-program
bug follows from this audit.

The response creates **14 language proposal issues plus one reassessment issue**,
all on the existing Silver board in Backlog, with no new milestone. It splits
Fable's broad text/package groups where initialization, input inspection,
private visibility and multiunit selection need different completion boundaries.
Each issue names included forms, dependencies and residual limits; an area-level
stage label alone is not coverage. Live status belongs to those issues/board.

## Independent response to the review

Accept the verified exclusions, callable/package asymmetry, omitted input-only
procedures, String/subtype queries, predefined subtype marks, explicit String
buffer declarations and stale #11/#12 bodies. Preserve the initial narrow
completed deliveries. Unsupported capability is not an implementation defect.
The review ran no program/proof; costs, producer behavior and sample feasibility
remain unvalidated. The response checked material additions/groupings against
current language rules, actual issue bodies and the pinned Ada/SPARK text.

Several recommendations need qualification:

- #442's later owner instruction already authorizes this cleanup and scoped
  Backlog filing before the next feature selection. An additional filing decision
  or gate is unnecessary. The one-committed/one-provisional active queue does not
  prohibit unselected Backlog proposals; no new implementation batch is selected.
- Prior policy did not require one ticket for every exclusion. This is a useful
  closure improvement, not a retroactive claim that every unticketed Ada form was
  a policy breach. Current limits remain until a separately selected expansion;
  “retained limit” below is not an invented permanent owner ban.
- The current #395 body already has the correct 15-task count. It receives named
  residual links, not a false stale-count correction. #33 I12 also covers other
  review-disposition work, so its whole checkbox must not be ticked merely because
  local `use` now has a disposition.
- G47's two-whole-object form cannot fit today's constrained index subtype under
  Ada RM 4.5.3(6),(8); this does not ban every component/slice concatenation.
  G44 aggregate assignment also applies to anonymous arrays. G46 does not require
  unconstrained arrays for every possible use. Avoid blanket impossibility claims.
- String attributes follow Ada RM 4.9(8),(32): nominal static constraints and
  static String constants matter. Exact elaborated bounds alone are insufficient.
  `First_Or_Default` selects its supplied default when the argument is absent, so
  different defaults can produce different results; G54 is not simply redundant.
- SPARK RM 7.7 rule 10 distinguishes same-unit/preelaborated calls from other
  elaboration-time calls. Existing Oracle and inherited rules constrain proposed
  cross-unit elaboration; this record does not adopt a blanket new pragma ban or
  claim all package growth needs an Oracle amendment.
- Automatic effect summaries, initialization models and resource derivations need
  design, but the review does not establish that every implementation choice needs
  a new owner approval. Actual policy/guarantee changes and feature selection stay
  with the owner; routine work within an authorized scope follows existing rules.
- The suggestions to reopen general while-loop policy, change ordering or start
  probes are not adopted. No Worca work or #396 administrative disposition is
  selected; Worca stays stopped. Non-Rosetta
  driver ideas fit the roadmap's existing recognition of input/modularity gaps;
  recording them authorizes no samples or implementation.

## Scoped Backlog proposals

Issue bodies are the detailed completion boundaries. This index is a mapping,
not a second scheduling database or a proposed execution order.

| Issue | Named outcome | Audit ownership |
| --- | --- | --- |
| [#444](https://github.com/berkeleynerd/silver/issues/444) | scalar calls and ordinary operator spelling in expressions | G01, G28, G30; N-08 |
| [#445](https://github.com/berkeleynerd/silver/issues/445) | output and argument effects through procedure calls | G05 procedure half, G08 output expressions, G24; N-05, N-06 |
| [#446](https://github.com/berkeleynerd/silver/issues/446) | Main-local routine frames and package-call composition | G02, G05 function half, G06 omitted in, G16 immutable half, G17 |
| [#447](https://github.com/berkeleynerd/silver/issues/447) | finite-loop exits and subprogram return flow | G03, G15, G52 |
| [#448](https://github.com/berkeleynerd/silver/issues/448) | String bounds and Integer subtype names as values | G26, G38; N-01, N-02, N-03 |
| [#449](https://github.com/berkeleynerd/silver/issues/449) | array fill, nested reads and whole-array values | G42 others, G43, G44, G45 |
| [#450](https://github.com/berkeleynerd/silver/issues/450) | bounded array interfaces and read-only element iteration | G09, G11, G12, G13, G14 single component, G48 read-only half, G50 |
| [#451](https://github.com/berkeleynerd/silver/issues/451) | named Boolean-array and iteration parity | G25, G39, G40, G49 |
| [#452](https://github.com/berkeleynerd/silver/issues/452) | bounded String construction and scalar text forms | G31 Integer prefixes, G34, G36; N-04, N-07 Character route, N-11 |
| [#453](https://github.com/berkeleynerd/silver/issues/453) | inspect bounded command-line text | G35, G33 |
| [#454](https://github.com/berkeleynerd/silver/issues/454) | Character values and constrained Strings across routines | G08, G10, G23 |
| [#455](https://github.com/berkeleynerd/silver/issues/455) | private package helpers, constants and subtypes | G18; N-09 |
| [#456](https://github.com/berkeleynerd/silver/issues/456) | bounded array state and interfaces in packages | G22 |
| [#457](https://github.com/berkeleynerd/silver/issues/457) | body-less packages and bounded application imports | G20, G21, G53 application-package use |
| [#458](https://github.com/berkeleynerd/silver/issues/458) | reassess remaining scalar and array stage tasks | N-16 |

## Original ID dispositions

Rule-level citations are retained under the same IDs in the initial audit and
external consolidation. A row may name multiple subscopes; every residual half
has a reason or a scoped issue, rather than disappearing when its first tier lands.

| ID | Candidate scope | Disposition and boundary |
| --- | --- | --- |
| G01 | Expression-level scalar calls | Scoped in [#444](https://github.com/berkeleynerd/silver/issues/444): executable positions, nested actuals and declaration initializers are named separately. Package elaboration calls retain G19's limit. |
| G02 | Local initializers read incoming formals | Scoped in [#446](https://github.com/berkeleynerd/silver/issues/446); Main-local parity, since package frames already bind captures/formals before locals. |
| G03 | Early/nested function and procedure returns | Scoped in [#447](https://github.com/berkeleynerd/silver/issues/447): function early returns retain a terminal return; ordinary procedure return has its own initialization boundary. |
| G04 | Defaults and omitted actuals | Retained limit: every formal is supplied explicitly. This keeps default-expression visibility/evaluation outside the present call model; no driver selects expansion. Not a permanent prohibition. |
| G05 | Zero-formal local routines | Procedure half in [#445](https://github.com/berkeleynerd/silver/issues/445); function half in [#446](https://github.com/berkeleynerd/silver/issues/446). Zero-formal package routines are already admitted. |
| G06 | Omitted modes and grouped formal names | Omitted `in` in [#446](https://github.com/berkeleynerd/silver/issues/446) requires re-derived storage accounting. Grouped names remain a deliberate convenience limit with N-15: explicit declarations suffice and shorter spelling changes the capacity derivation. |
| G07 | Local subtype declarations/type shadowing | Retained limit: earlier Main-level subtypes already serve local bodies. Local subtype environments and normal type shadowing need a separate scope; no expansion selected. |
| G08 | Routine-local Character/String values and operations | Locals and fixed-bound value operations in [#454](https://github.com/berkeleynerd/silver/issues/454); output-argument String expressions in [#445](https://github.com/berkeleynerd/silver/issues/445). Unconstrained local/interface bounds remain research. |
| G09 | Routine-local arrays | Initialized bounded local objects in [#450](https://github.com/berkeleynerd/silver/issues/450), dependent on frame/aggregate rules. New local named-type declarations and type shadowing remain unselected type-environment work; they are not silently included. |
| G10 | Character/String signatures/results | Character formals/results and constrained String formals in [#454](https://github.com/berkeleynerd/silver/issues/454). String-valued function results and unconstrained formals remain research because result bounds and per-frame length facts need a separate contract-free design. |
| G11 | Writable array formals | Both `in out` and `out` in [#450](https://github.com/berkeleynerd/silver/issues/450); `out` depends on complete initialization/whole-array values, not the current advisory that withholds a flow fact. |
| G12 | Array-valued results | Constrained same-type results in [#450](https://github.com/berkeleynerd/silver/issues/450), dependent on construction/local arrays and [#449](https://github.com/berkeleynerd/silver/issues/449) for consumption. Unconstrained results remain research. |
| G13 | Array input expressions/aggregates | Same-type aggregate actuals in [#450](https://github.com/berkeleynerd/silver/issues/450). Slices, concatenations and unconstrained values retain G46/G47's broader dispositions. |
| G14 | Array components as writable scalar actuals | Single component targets in [#450](https://github.com/berkeleynerd/silver/issues/450); pairs from one array remain research pending a decidable index-alias rule. Ordinary interval facts do not imply index disequality. |
| G15 | Path-dependent output initialization | Scoped in [#447](https://github.com/berkeleynerd/silver/issues/447); every returning path must initialize every output. The leading prefix remains until that rule and its assurance are delivered. |
| G16 | Outer value reads/capture | Earlier immutable Main/package constants in [#446](https://github.com/berkeleynerd/silver/issues/446). Mutable outer reads/writes remain research requiring capture/effect/alias rules; package-call effects are separately named there. Corrects the initial merged note's contradictory C16/C17 wording. |
| G17 | Local routines call package routines | Scoped in [#446](https://github.com/berkeleynerd/silver/issues/446), including transitive state effects and any affected [#419](https://github.com/berkeleynerd/silver/issues/419) caller analysis. |
| G18 | Private package helper routines | Scoped with private constants/subtypes in [#455](https://github.com/berkeleynerd/silver/issues/455); earlier-only calls and full-domain checking remain explicit. |
| G19 | Executable package elaboration | Retained limit: ordered initialized declarations serve the current scalar package. No executable-elaboration expansion is selected. Calls within a unit and calls into another unit have different SPARK elaboration rules; no blanket claim that all such calls are forbidden by Ada is made. |
| G20 | Multiple application package dependencies | A bounded star of independent packages in [#457](https://github.com/berkeleynerd/silver/issues/457); general dependency graphs and cross-unit elaboration calls remain research requiring unit-order/resource and pinned SPARK rule analysis. [#421](https://github.com/berkeleynerd/silver/issues/421) is a coordination dependency, not existing implementation coverage. |
| G21 | Data-only/body-less package specs | Scoped in [#457](https://github.com/berkeleynerd/silver/issues/457) with Ada's actual body requirement and exact file selection, preceding broader imports. |
| G22 | Package arrays/state/interfaces | Private array state and exported named types/interfaces in [#456](https://github.com/berkeleynerd/silver/issues/456); writable modes coordinate with [#450](https://github.com/berkeleynerd/silver/issues/450). Both cross-unit identity and state effects have completion boundaries. |
| G23 | Package Character/String values/interfaces | Constants, private state and interfaces for Character/fixed-bound Strings in [#454](https://github.com/berkeleynerd/silver/issues/454); unconstrained String results/formals remain research. |
| G24 | Routine output, validity and Reject | All three existing operations in local/package procedures in [#445](https://github.com/berkeleynerd/silver/issues/445). Task/protected output stays with [#421](https://github.com/berkeleynerd/silver/issues/421)'s own decision; externally effectful functions are not implied. |
| G25 | Named Boolean-array inputs | Scoped with named types and formal bounds queries in [#451](https://github.com/berkeleynerd/silver/issues/451); avoids a second ownership gap between type and callable work. |
| G26 | Subtype aliases/chains | Static nonempty contained Integer subtype chains in [#448](https://github.com/berkeleynerd/silver/issues/448); preserves type identity and hiding. |
| G27 | Explicit scalar conversions | Unselected research: existing checked assignment offers range narrowing; expression conversions remain useful possible syntax, not semantically impossible. Revisit with a concrete conversion/new-type driver and complete range-check rules. |
| G28 | Integer abs | Scoped in [#444](https://github.com/berkeleynerd/silver/issues/444), with full-domain overflow checks including Integer's minimum value. |
| G29 | Exponentiation | Unselected research under the generated exponentiation direction. Static/dynamic exponents need distinct obligation and intermediate-bound evidence; no producer behavior or automatic discharge was tested here. Not #92’s numeral-exponent cap. |
| G30 | Ordinary grouping and precedence | Single-operation/unary and mixed-precedence forms in [#444](https://github.com/berkeleynerd/silver/issues/444). Same-level chains retain the current restriction pending the explicit reassociation/policy decision; static review is not native validation. |
| G31 | Additional scalar Image forms | Integer subtype/object prefixes in [#452](https://github.com/berkeleynerd/silver/issues/452). Boolean/Character Images and `Standard.Integer` qualification remain unselected; new text/bound rules need a driver. Integer's inherited leading blank is preserved. |
| G32 | Boolean ordering | Retained limit: current Boolean logic/equality serves the identified uses; no concrete ordering driver was identified. This is a scope choice, not an Ada restriction or a proof of negligible value. |
| G33 | Character ordinal operations | Scoped as selected operations for [#453](https://github.com/berkeleynerd/silver/issues/453); the domain of `Val` remains an explicit future choice. Already recorded as a possible convenience, so not a newly discovered promise or bug. |
| G34 | Character concatenation | Scoped in [#452](https://github.com/berkeleynerd/silver/issues/452); also supplies Character output through the existing String API without an extra direct-output ticket. |
| G35 | Input-dependent String inspection | Static guarded positions and same-binding range traversal in [#453](https://github.com/berkeleynerd/silver/issues/453); general symbolic indexing remains research. This is valuable new behavior, but not the only candidate with a capability benefit. |
| G36 | String slice assignment | Scoped in [#452](https://github.com/berkeleynerd/silver/issues/452) with bounds, equal length, overlap semantics and N-11’s separate conditional-slice decision. Guarded bulk append is not claimed complete while that dependency remains unresolved. |
| G37 | Lexicographic String ordering | Unselected broader String-ordering direction. No selected driver requires the new comparison rules; it is not made an obligation merely because Ada defines it. |
| G38 | General/symmetric length predicates | Merged as a named subscope of [#448](https://github.com/berkeleynerd/silver/issues/448); coordinate the length-literal overlap with [#93](https://github.com/berkeleynerd/silver/issues/93) without changing that issue’s authorization or marking it complete. |
| G39 | Named Boolean-array types/objects | Scoped in [#451](https://github.com/berkeleynerd/silver/issues/451) with positive nominal type identity and read-only interfaces. |
| G40 | Boolean-array bounds queries | Scoped in [#451](https://github.com/berkeleynerd/silver/issues/451), explicitly covering types, objects and formals; shares bounds machinery with [#448](https://github.com/berkeleynerd/silver/issues/448). |
| G41 | Inline array component constraints | Retained convenience limit: a named Integer subtype supplies the same component domain. No standalone expansion selected; a later array-declaration plan may explicitly include it. |
| G42 | Additional aggregate forms | `others` in [#449](https://github.com/berkeleynerd/silver/issues/449) requires a justified replacement cell-accounting rule. Mixed/named/range/bracket forms and extra grouping retain the narrow-reader scope limit; no expansion or numeric cap selected here. |
| G43 | Array reads within subscripts | One level in [#449](https://github.com/berkeleynerd/silver/issues/449), with both index domains checked. Arbitrary depth remains unselected pending cost/source-proof scope; scalar snapshots remain a workaround. |
| G44 | Whole-array transfer | All three subforms in [#449](https://github.com/berkeleynerd/silver/issues/449): same-type object initialization/copy, object assignment, and aggregate assignment. The latter also applies to anonymous arrays; the review's blanket 'named types only' wording is too broad. |
| G45 | Whole-array comparisons | Named same-type equality/inequality in [#449](https://github.com/berkeleynerd/silver/issues/449); Boolean comparison depends on named Boolean types. Distinct anonymous declarations are not one Ada type. |
| G46 | Array slices as values | Unselected research. Some constrained slice comparisons/assignments may be useful; unconstrained types are not logically required for every use. A complete result/consumer and bounds model is not yet selected. |
| G47 | Array concatenation | Reject the near-term two-whole-object proposal: today’s nonempty constrained type cannot hold the sum under Ada RM 4.5.3(6),(8). Component/slice/unconstrained forms remain broader research, not a blanket Ada ban on array concatenation. The Rosetta task is already delivered via copy loops. |
| G48 | Mutable iteration/element writes | Read-only traversal of mutable arrays in [#450](https://github.com/berkeleynerd/silver/issues/450) with transitive no-write conditions. Writes through elements remain research because actual element aliases need an additional model; no hidden snapshot is proposed. |
| G49 | Boolean element iteration | Read-only Boolean binders in [#451](https://github.com/berkeleynerd/silver/issues/451); no predicate facts recovered from stored values. |
| G50 | Element iteration over array inputs | Scoped in [#450](https://github.com/berkeleynerd/silver/issues/450); retains real component identity and full declared component domains. |
| G51 | Boolean enumeration range loops | Retained limit: current conditionals/counting forms suffice for identified drivers; no new enumeration-loop scope selected. Character enumeration loops are also unselected, not silently covered. |
| G52 | Finite-loop exit | Innermost `exit`/`exit when` in [#447](https://github.com/berkeleynerd/silver/issues/447); general while loops retain N-13's separate research disposition. |
| G53 | Use visibility and package-name hiding | Application context `use P` in [#457](https://github.com/berkeleynerd/silver/issues/457). Local runtime `use`, `use type`, renamings and package-name hiding retain the current bounded visibility model: qualified names/context use suffice, and homograph/hiding rules need separate scope. [#33](https://github.com/berkeleynerd/silver/issues/33) I12's local-use clause is dispositioned without closing its unrelated work. |
| G54 | First_Or_Default forms/placement | Retained first/unique/literal-default limit and broader argument-API direction, already recorded historically. It preserves the one-input elaboration/path model; no expansion selected. Repeated calls with different defaults need not return the same value when the argument is absent, so semantic redundancy is not the reason. |

## Review additions and crosswalk

N-01–N-16 retain the consolidated review's identifiers. These include merged
observations and planning decisions, not sixteen additional independent features.

| ID | Addition | Disposition |
| --- | --- | --- |
| N-01 | String bound/length values and Range | [#448](https://github.com/berkeleynerd/silver/issues/448); dynamic indexing separately in [#453](https://github.com/berkeleynerd/silver/issues/453). Ada staticness depends on nominal constraints or a static String constant, not exact runtime bounds alone. |
| N-02 | Subtype attributes and ranges | [#448](https://github.com/berkeleynerd/silver/issues/448); optional `Min`/`Max` remains an unselected convenience, since ordinary comparisons suffice for current drivers. |
| N-03 | Natural and Positive | [#448](https://github.com/berkeleynerd/silver/issues/448), including hiding by declarations already legal today. |
| N-04 | Constrained String declarations/fill | [#452](https://github.com/berkeleynerd/silver/issues/452); the constrained subtype feeds [#454](https://github.com/berkeleynerd/silver/issues/454) without implicitly admitting its interfaces. |
| N-05 | Input-only procedures | [#445](https://github.com/berkeleynerd/silver/issues/445); promoted from original callable B09 because it is a prerequisite for the ordinary printing helper. |
| N-06 | String expressions in procedure output | [#445](https://github.com/berkeleynerd/silver/issues/445); distinct from requiring a local String object. |
| N-07 | Non-String output | Character concatenation route in [#452](https://github.com/berkeleynerd/silver/issues/452). Direct Character APIs, Boolean output and trimming Integer Image remain unselected language/library choices; no inherited Image meaning changes. |
| N-08 | Expression functions | Explicit named subscope of [#444](https://github.com/berkeleynerd/silver/issues/444), with scalar results and the same full-domain guarantees; not just parser sugar assumed proved. |
| N-09 | Private package constants/subtypes | [#455](https://github.com/berkeleynerd/silver/issues/455), alongside private helpers and ordered visibility. |
| N-10 | Specification-level mutable variables | Retained limit: initialized private state plus exported operations preserves the current encapsulation/elaboration model. Public mutable state and its SPARK elaboration constraints need a selected use case; no permanent ban is adopted. |
| N-11 | Conditional nonstatic slices | Pending dependency in [#452](https://github.com/berkeleynerd/silver/issues/452). Keep the present rule; no experiment is authorized by #442. A selected narrower rule requires complete frontend/native evidence, not just reachable examples. |
| N-12 | Rejection diagnostics | Existing conditional [#4](https://github.com/berkeleynerd/silver/issues/4) remains Backlog. This review records the fixed-message usability evidence; it does not decide that the deferral trigger has occurred or start a diagnostic implementation. |
| N-13 | General while loops | Unselected research: finite automatic admission/termination or a separately justified persistent-program semantics needs its own design. #418’s restricted task loops do not automatically admit sequential while loops or settle their policy. |
| N-14 | Failure status and more input APIs | Broader direction with explicit reason: each new external API needs behavior, failure and trusted-boundary contracts. Existing Reject is argument-shell-specific; numeric parsing, stderr and additional arguments are not covered by capacity #93. |
| N-15 | Declaration conveniences | Retained grouped-formal/multi-name-object/named-number limits; explicit declarations work and shorter spellings affect source-derived storage. Omitted `in` alone is scoped in #446. No blanket permanent no-expansion decision is inferred. |
| N-16 | Stage 2/3 reassessment | [#458](https://github.com/berkeleynerd/silver/issues/458), all 12 remaining tasks. Expressibility remains unverified; #11/#12 bodies are refreshed from the existing render without changing assessments or support. |

Specialist IDs remain in their exact reports. This crosswalk also retains smaller
observations that the consolidation mentioned outside its N table:

| Specialist observations | Consolidated home/disposition |
| --- | --- |
| N-CALLABLES-01, N-COVERAGE-09 | N-05 / #445; input-only procedures and output prerequisite |
| N-CALLABLES-02 | N-08 / #444; expression functions |
| N-CALLABLES-03, N-COVERAGE-06 | G02/G05/G16/G17 / #446; parity observation, not another feature count |
| N-CALLABLES-04/-05 | N-09 / #455 and N-10 retained public-state limit |
| N-CALLABLES-06 | G10/G12/G23 research boundary: unconstrained formals/results require a separate per-frame bounds design |
| N-CALLABLES-07 | N-06 / #445; expressions need not require String locals |
| N-CALLABLES-08, N-COMPLETENESS-07 | N-12 / existing conditional #4 |
| N-CALLABLES-09 | Functions calling procedures and spec/body completion reordering remain unselected research. They need purity/effect and finite-call-order analysis; private helpers #455 do not silently include them. |
| N-CALLABLES-10; N-VALUES-01/-02; N-COVERAGE-01/-02/-04; N-COMPLETENESS-01/-02/-03 | N-01/N-02/N-03 / #448. String element iteration and Character enumeration loops remain broader unselected binder/alias work; optional `Min`/`Max` stays a convenience limit. |
| N-VALUES-03, N-COVERAGE-05, N-COMPLETENESS-04 | N-04 / #452, with constrained interfaces in #454 |
| N-VALUES-04/-06, N-COVERAGE-03, N-COMPLETENESS-05 | N-07; Character via #452, other formatting/API routes unselected |
| N-VALUES-05 | N-11 / #452 conditional dependency; no probe run |
| N-VALUES-07, N-COVERAGE-07 | Fixed-length String arrays and wider integer types remain broader research: composite storage/type domains need their own scope. Existing probe/refusal history is retained in the bounded-text sample record; no probe is rerun or inferred successful. |
| N-COVERAGE-08 | N-16 / #458; static assessment suggestions, not current support |
| N-COVERAGE-10 and completeness §9 | Informational wording/metadata follow-up under [#6’s scoped comment](https://github.com/berkeleynerd/silver/issues/6#issuecomment-7280443735): inherited formal syntax, temporal qualifier, expression-grouping purpose and stale shared-name descriptions. No behavior failure or language/catalogue edit in #442. |
| N-COMPLETENESS-06/-08/-09 | N-14/N-13/N-15 broader input/loop direction and retained declaration limits |
| N-COMPLETENESS-10 | Candidate non-Rosetta drivers recorded in roadmap direction and relevant issue motivations; no new supported sample |

The initial broader callable/value lists remain visible in the retained audit:
recursion, overloads, generic/nested/private type systems, new scalar families,
null/dynamic/unconstrained/multidimensional arrays, general loop-carried relational
analysis and additional external APIs remain unselected research because their
admission/composition contracts are not scoped. Oracle-prohibited author facts,
inherited Ada rules, ASCII policy and existing conservative analysis/resource
limits do not automatically become work items. In particular nested `xor` and
per-type array cardinality are not silently assigned to #92/#93, whose actual
bodies and deferred authorizations remain unchanged.

## Future choices and closure check

No unresolved owner choice blocks completion of this planning cleanup. The
following choices remain explicit for a future feature selection: same-level
arithmetic reassociation and any application advisory policy (#444); initializer
and transitive procedure-effect models (#444–#446); justified cell accounting
for `others` (#449); constrained String/interface rules (#452/#454); whether to
investigate narrower conditional slices (#452); Character ordinal/formatting
routes (#453 and N-07); general while-loop direction (N-13); and whether the
existing diagnostics trigger has occurred (#4). No replacement limit, Oracle
amendment, experiment or reprioritization is adopted here.

This inventory exercises the amended [planning closure rule](planning.md#delivery-batches)
and [closing-review check](../development.md#goal-and-review-bookkeeping): all
54 original IDs and all 16 consolidated additions have a disposition; grouped
issues name the included positions/interactions and dependencies; retained limits
and research have reasons. #11/#12 reflect the current 1/11-task render and link
scoped residuals, #395 links text subscopes while remaining broad/unsupported,
and #33 preserves its unrelated work. All new proposals are Open/Backlog; #442
closes through its completion commit in PR #459. No stage identifier, assessment,
language rule, catalogue, sample, compiler, runtime, proof or Oracle changed.

Independent readiness review of `f4a0be98fe` found no consequential findings;
the [issue handoff](https://github.com/berkeleynerd/silver/issues/442#issuecomment-7280746558)
records its coverage and limits. The owner then
[authorized the merge](session-memory.md#2026-11-30--merge-language-planning-coverage).
This final status update changes no disposition, proposal scope or assurance
input, so the documentation and review evidence remains applicable.

The [closing checks](evidence/language-planning-coverage-442-20261130/closing-check.json)
record documentation validation: original audit/review bytes and hashes checked (with
recorded presentation changes), all G/N IDs checked for unique complete coverage,
issue bodies/board statuses checked, local Markdown links and whitespace checked,
and the documentation diff reviewed. This Linux x86_64 task ran no builds,
tests, proofs or experiments. CLI memory was not updated.

## Round record

| Work | Model/effort | Result | Measurements |
| --- | --- | --- | --- |
| Initial inventory | Three selected GPT-6.1 Sol / Extra High specialists and lead; runtime settings unavailable in original record | 54 provisional G references and two consolidations, now qualified | Complete time/tokens/cost unavailable |
| Completion guidance | Selected GPT-6.1 Sol / High drafting and lead review | Existing planning/development checklists amended; existing issue statuses preserved | Documentation only; no tests/proofs |
| Independent review | Runtime-observed Fable 5.2 / Max / Ultracode, four scopes plus lead | First attempt incomplete; original two successes reused, interrupted two retried, full consolidation accepted | Exact timings and cumulative usage in review metadata; no billing claim |
| Reconciliation delivery | Selected GPT-6 Astra / Extra High; live setting not independently observable here | 70 reference dispositions, 15 scoped Backlog proposals, umbrella/body and workflow reconciliation prepared for PR review | Linux x86_64; tokens/cost and complete lead elapsed unavailable; no implementation validation |
| Independent readiness review | Selected GPT-6 Astra / Extra High; live setting not independently observable here | Accepted `f4a0be98fe` with no consequential findings; checked dispositions, substantive live issue scopes, policy boundaries and retained review limits | Read-only; complete elapsed/token/cost unavailable; no tests/proofs |
