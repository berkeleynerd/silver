# Language planning coverage audit — 2026-11-30

**54 concrete residual capability items lack a scoped open follow-up: 22 have no
open feature coverage; 32 have only umbrella-level coverage.** This is a count of
items requiring a planning disposition, not 54 approved implementations or an
estimate that exactly 54 PRs are needed. Related items may form a coherent batch;
independent outcomes must remain named and reviewable inside it.

This audit was requested after discovering that ordinary scalar-function calls
inside expressions have no dedicated ticket. It covers current exclusions and
unfinished interactions adjoining already delivered language capabilities, not
every construct that Ada or SPARK could theoretically offer. Existing narrow
support claims and completed proof results are unchanged. A justified current
restriction is not itself a compiler defect; leaving its possible continuation
in prose alone is a planning-coverage problem.

## Evidence and method

- Merged input: `53240e2e603a7b096eab471e6c49a6043cc3aee9`; inspected worktree
  HEAD `21d96dbc3c2f5ee3f53d276284b49605984519e4` has the same tree
  `d4f790c57acc6f787d0bb35d2dbd1a3c926b04b8`.
- Reviewed current `language.md`, relevant capability records and `roadmap.md`
  against the full bodies of **121 open GitHub issues**, retained in
  [the issue snapshot](open-issues.json.gz). Closed delivery issues count as history,
  not open coverage for their excluded forms.
- Three selected GPT-6.1 Sol / Extra High inventory subthreads supplied
  [callable/package evidence](callables.md), [value/array/String/loop evidence](values.md)
  and [cross-cutting roadmap evidence](roadmap.md). The lead reconciled their
  scope, overlaps and issue mappings. A separate inventory reviewer confirmed
  all 54 unique rows, the two consolidations and the 22/32 coverage split.
  Runtime-confirmed model/effort and complete
  token/cost measurements are unavailable. This is a planning inventory, not a
  new proof or comprehensive correctness review.
- Subthread inventories supplied 56 core candidate rows. The lead combined
  C16/C17 (outer-value access and its package-constant case) and C26/R1 (package
  and local use visibility), leaving **54**. The Boolean-array input-parameter
  gap C27 was explicitly checked to avoid an ownership omission.
- “Umbrella-only” means a broad issue names the area but does not define this
  remaining increment's supported forms, next outcome and completion boundary.
  The largest placeholders are #11 and #12; #395 and #33 cover parts of a few
  other rows. Merely mentioning an exclusion is not scoped implementation work.
- These are finite candidate scopes for triage. Some are smaller syntax
  conveniences, others require substantial proof/state machinery. The count
  depends on the displayed grouping and is not a count of every excluded syntax
  production. No issue was filed, no implementation selected, and no validation
  process was launched by this audit.

## Count by area

| Area | Candidate items | No open feature coverage | Umbrella-only |
| --- | ---: | ---: | ---: |
| Callables and packages | 25 | 14 | 11 |
| Values, arrays, Strings and loops | 27 | 7 | 20 |
| Visibility and existing input API | 2 | 1 | 1 |
| **Total** | **54** | **22** | **32** |

## Complete residual inventory

The audit IDs below are local inventory references, **not GitHub issue numbers**.
Evidence references name the exact rows in the linked subthread reports; those
rows retain the source line ranges, purpose of the current restriction, open
issue mappings and dependencies. The source link pins each item's first language
rule at the merged commit.

| Audit ID | Candidate scope requiring disposition | Coverage | Evidence |
| --- | --- | --- | --- |
| G01 | Scalar function calls within expressions, including nested actuals, initializers, arithmetic/guards, output/Image, subscripts, bounds, returns, and array-cell RHSs | No scoped feature coverage | [C01](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L565) |
| G02 | Local initializers may read incoming formals (`Local : Integer := Input;`) | No scoped feature coverage | [C02](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L549) |
| G03 | Early or nested returns in functions and ordinary procedure return statements | No scoped feature coverage | [C03](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L565) |
| G04 | Defaulted parameters and omitted actuals | No scoped feature coverage | [C04](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L537) |
| G05 | Zero-formal Main-local functions/procedures | No scoped feature coverage | [C05](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L537) |
| G06 | Ordinary scalar formal declaration conveniences: omitted `in` and grouped formal names | No scoped feature coverage | [C06](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L527) |
| G07 | Subprogram-local named Integer subtype declarations and normal type shadowing | Umbrella-only | [C07](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L555) |
| G08 | String/Character local objects and their admitted operations in routine bodies | Umbrella-only | [C08](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L549) |
| G09 | Subprogram-local array objects/declarations | Umbrella-only | [C09](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L555) |
| G10 | String/Character function/procedure signatures and results | Umbrella-only | [C10](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L529) |
| G11 | Writable array `out` / `in out` formals | Umbrella-only | [C11](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L652) |
| G12 | Array-valued function results | Umbrella-only | [C12](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L541) |
| G13 | Array aggregates/expressions as input actuals, rather than only bare existing objects/formals | Umbrella-only | [C13](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L603) |
| G14 | Mutable scalar array components as writable actuals | Umbrella-only | [C14](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L706) |
| G15 | Output formal initialization through ordinary guarded/control flow, rather than mandatory declaration-ordered leading assignments | Umbrella-only | [C15](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L658) |
| G16 | Local routines read visible outer values, including selected package public constants | No scoped feature coverage | [C16 + C17](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L552) |
| G17 | Existing Main-local routines call selected package routines | No scoped feature coverage | [C18](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L869) |
| G18 | Private helper routines in package bodies | No scoped feature coverage | [C19](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L823) |
| G19 | Executable package elaboration statement sequences | No scoped feature coverage | [C20](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L802) |
| G20 | Multiple application package dependencies | No scoped feature coverage | [C21](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L738) |
| G21 | Data-only library package specifications with no required body/routine | No scoped feature coverage | [C22](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L738) |
| G22 | Package-owned named arrays, array state and array interfaces | Umbrella-only | [C23](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L786) |
| G23 | Character/String package constants, state and interfaces | No scoped feature coverage | [C24](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L789) |
| G24 | Ordinary procedure bodies may use admitted I/O, input queries and Reject | No scoped feature coverage | [C25](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L572) |
| G25 | Read-only named Boolean-array input parameters in local functions/procedures | Umbrella-only | [C27](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L528) |
| G26 | Integer subtype aliases/chains | Umbrella-only | [V01](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L313) |
| G27 | Explicit Integer/subtype conversions | Umbrella-only | [V02](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L319) |
| G28 | Integer `abs` expressions | Umbrella-only | [V03](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L387) |
| G29 | Integer exponentiation expressions | Umbrella-only | [V04](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L387) |
| G30 | Ordinary Ada scalar expression grouping/precedence | Umbrella-only | [V05](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L359) |
| G31 | Scalar Image beyond the exact predefined Integer form | Umbrella-only | [V06](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L319) |
| G32 | Boolean ordering predicates | No scoped feature coverage | [V07](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1599) |
| G33 | Selected Character ordinal conversions/attributes | No scoped feature coverage | [V08](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L928) |
| G34 | Character operands in String concatenation | No scoped feature coverage | [V09](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L940) |
| G35 | Guarded indexing/slicing of input-dependent Strings | No scoped feature coverage | [V10](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L947) |
| G36 | String slice assignment targets | No scoped feature coverage | [V11](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L969) |
| G37 | Lexicographic String ordering | No scoped feature coverage | [V12](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1590) |
| G38 | General Integer expressions and symmetric orientation in String-length predicates | No scoped feature coverage | [V13](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1590) |
| G39 | Standalone named constrained Boolean-array types/objects | Umbrella-only | [A14](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1035) |
| G40 | Static bounds queries on existing Boolean arrays | Umbrella-only | [A15](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1124) |
| G41 | Inline array component range constraints | Umbrella-only | [A16](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1035) |
| G42 | Additional bounded array aggregate forms | Umbrella-only | [A17](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1039) |
| G43 | Array-component reads inside subscripts | Umbrella-only | [A18](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1010) |
| G44 | Whole-array initialization from values, copying and assignment | Umbrella-only | [A19](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1000) |
| G45 | Whole-array equality/inequality | Umbrella-only | [A20](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1110) |
| G46 | Array slices as values | Umbrella-only | [A21](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1110) |
| G47 | Array concatenation | Umbrella-only | [A22](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1110) |
| G48 | Mutable-array element iteration and writes through elements | Umbrella-only | [L23](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1272) |
| G49 | Boolean-array element iteration | Umbrella-only | [L24](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1189) |
| G50 | Element iteration over existing read-only array formals | Umbrella-only | [L25](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1272) |
| G51 | Boolean enumeration range loops | Umbrella-only | [L26](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L480) |
| G52 | Early `exit` from admitted finite loops | Umbrella-only | [L27](values.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L1220) |
| G53 | Local/runtime and application-package use visibility | Umbrella-only | [R1](roadmap.md), [C26](callables.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L184) |
| G54 | Broader placement/forms of the existing `First_Or_Default` input operation | No scoped feature coverage | [R2](roadmap.md) · [source](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/language.md#L288) |

## Most surprising everyday omissions

The first group to consider for usability is expression-level calls, local
initializers that read parameters, ordinary expression precedence, early
return/finite-loop exit, writable array interfaces, whole-array value transfer,
String/Character callable support, and ordinary package-to-local-routine
composition. These are prioritization suggestions, not a newly authorized queue.
They expose why measuring only Rosetta stage growth misses common developer
expectations.

## Excluded from the 54

- **Already scoped work:** #417–#422 cover the selected remaining Ravenscar/Jorvik
  queue; #92/#93 and their prerequisites cover source/operator/value capacity.
  These have real issues and must not be duplicated as hidden work.
- **Broader future families:** the subthreads separately identify ten broader
  callable/package possibilities and nine broader value/control-flow
  possibilities. Examples include recursion, overloads, nested/generic packages,
  new scalar types, null/dynamic/unconstrained/multidimensional arrays and general
  finite while loops. These are visible exclusions or candidate areas, not
  additional approved work packages counted here.
- **Generated horizon:** Rosetta currently has 44 stage groups. The supported
  baseline plus three open stage trackers leave **40 generated future groups
  without dedicated stage issues**. This is partly deliberate under the rule to
  ticket only near-term stages, overlaps the core/broader inventories and must
  not be added to 54. Records, enumerations and other new families remain visible
  long-range direction, not hidden promises to implement all Ada.
- **Deliberate or inherited restrictions:** author annotations/pragmas prohibited
  by the Oracle, Ada type/parameter/assignment rules, conservative analysis
  choices, justified frontend restrictions, ASCII policy and explicit resource
  ceilings do not automatically become implementation obligations. Any proposed
  relaxation needs a reason and a bounded design. The subreports preserve these
  exclusions from the count rather than silently treating them as done.

This audit therefore establishes an evidence-backed current backlog gap, not a
finite exact count of all potential future language work.

## Why these items disappeared from actionable planning

[roadmap.md:1388–1393](https://github.com/berkeleynerd/silver/blob/53240e2e603a7b096eab471e6c49a6043cc3aee9/roadmap.md#L1388)
already says an unimplemented interaction must stay open. The workflow requires
issues for selected increments, but it does not require a scoped issue or an
explicit no-expansion disposition for every leftover interaction when a bounded
feature closes. The result is closed narrow delivery tickets plus prose
exclusions and broad stage placeholders. That is inadequate coverage for making
future priority decisions.

The umbrella issue bodies also lag the implemented language: #11 still lists
three tasks from October 25 where the current generated stage has one; #12 lists
15 where the current stage has 11. Updating a board Stage field did not refresh
the body into a useful list of unfinished work. #33 still literally says local
use clauses are untracked. The Rosetta corpus is useful, but the roadmap itself
notes that it underrepresents modularity, input handling and library design.

## Recommended repair using existing planning tools

1. Triage every G01–G54 row into a scoped open Backlog item, an explicitly named
   part of a coherent batch, or a deliberate limitation with its reason and
   whether any expansion is planned. Ticket creation is not implementation
   authorization. Do not open 54 vague placeholders to reproduce this problem.
2. Refresh #11/#12/#395 to link their actual remaining work, preserving narrow
   completed deliveries and historical evidence. Retain all other tracked
   capacity/tasking work and current holds.
3. Add one completion check to the existing planning/development workflow:
   every residual interaction identified by a delivery links to scoped open
   work or an explicit deliberate-limitation disposition. Include this check
   in the existing final review; no new database, release gate or scheduler.
4. Reassess the next language unit against the reconciled backlog. Expression
   calls remain a strong first usability increment; the existing Ravenscar
   priority should be changed only by the owner's selection.

This repair should precede another broad feature-selection decision. The audit
itself changes neither the language nor the authorized implementation queue.
