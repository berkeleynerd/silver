# #444 / #465 retained-report capacity closure

2026-11-30; bounded source/design subthread, selected GPT-6 Astra / Max.
Primary source inspected at `67a4db6f188bb69a15f82224282125ef892ae693` in
`tmp/named-array-parameters-410`. This file is the only edit. No producer,
compiler, test, native proof, Lean proof, or managed compute job was launched.
Inspection and arithmetic ran on Linux x86_64 with inherited affinity CPU 0–7.
Selected settings are not independently observed model-runtime telemetry.

The lead retained this analysis and clarified the internal default-name versus
serialized-name distinction below following the independent capacity review.
The numerical bound and source-count conclusions are unchanged.

**The sufficient successor envelope is 258,868,079 bytes for each retained
application package or Main report, leaving 9,567,377 bytes in the existing
268,435,456-byte allocation.** The corresponding local-subprogram envelope is
54,482,432 bytes. This is a source/producer-shape argument under the existing
pinned tool premises, at the same level as the inherited capacity accounts.
It does not establish the source semantics, complete assurance, or physical
portfolio completion required by #464/E2. No new capacity limit, acceptance
policy, Oracle premise, or merge authorization is proposed.

This finishes the counting joins left by
[the initial design](expression-call-capacity-design.md), using the retained
November 7/22 producer sources and November 30 producer packets. It does not
replace those historical accounts. The exact code changes below are proposed
for the primary owner; they have not been applied or tested here.

## 1. Direct dependency edges, including nested and zero-formal calls

All SPARK anchors below use revision
`42554fc241fcd1fdf08d3a2feccb3f86912acbc0`.

The missing `Generated_Calls` join is a direct-set pipeline:

1. [`Flow_Utility.Pick_Generated_Info_Internal`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_utility.adb#L270),
   its `Proc` at 320–367, includes the called entity of an `N_Function_Call`
   in a set. Returning `OK` at 627 and `Traverse_More_Proc` at 653–659 continues
   through actuals. Nested calls are found as their own source occurrences;
   this routine does not traverse a called function's body. Zero actuals do
   not prevent inclusion of the callee. Operator nodes are intrinsic at
   434–445. The user-defined equality, predicate, access, iterable and generic
   specialization alternatives are outside this selected grammar.
2. [`Create`'s CFG assembly](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-control_flow_graph.adb#L9049)
   iterates vertices and `Atr.Subprogram_Calls`, inserts `SC.E` in
   `FA.Direct_Calls` at 9067, and expressly excludes calls originating in
   inlined bodies at 9064. Nested packages are also excluded; their calls
   belong to their own package. The additional primitive-equality union at
   9133–9157 introduces no user callee for the admitted predefined scalar and
   nominal array types. The existing runtime/elaboration account is retained.
3. [`Preanalyze_Body`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_generated_globals-partial.adb#L503)
   copies `FA.Direct_Calls` into `Contr.Direct_Calls` at 503–519. Its selector
   at 2061–2071 takes this body path for both ordinary bodies and compatible
   expression-function bodies. `Write_Contracts_To_ALI` at 2709–2711 writes
   direct calls and proof dependencies as **separate entries**.
4. [`GG_Register_Calls`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_generated_globals-phase_1.adb#L152)
   serializes the given set; phase 2's [`EK_Direct_Calls` reader](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_generated_globals-phase_2.adb#L1881)
   inserts that set at 1893–1900. These are the writes to `Direct_Calls`;
   global-effect resolution does not replace it with a closure.
5. [`Generated_Calls`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_generated_globals-phase_2.adb#L525)
   returns `Direct_Calls(Caller)` at 525–531 and maps its entity names back to
   IDs at 534–542. The transitively closed `Subprogram_Call_Graph` built at
   891–942 and the separate `Proof_Dependencies` map are not this result.
6. [`Generate_Assumptions`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L1087)
   enumerates exactly this result at 1106–1107.
   [`Register_Assumptions_For_Call`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-assumptions.adb#L116)
   unions sets at 133–136. `Get_Assume_JSON` at 88–101 serializes only
   established claims, not every intermediate map entry.

Therefore every additional reported user caller/callee edge is backed by a
source call in that caller. Repeated calls and repeated discovery of the same
callee do not multiply a claim's dependencies. Neither an indirect-only leaf
nor a defining axiom creates a transitive reported edge.

Use the initial design's disjoint two-byte windows at callee identifier starts:
`E <= floor(S/2) = 2048` for `S = 4096`. This includes a bare one-letter package
function; the following separator exists in the complete unit. Distinct starts
cannot be adjacent, because adjacent identifier letters belong to the same
token. These windows are an independent count, not extra terms in the package
hidden-write inequality.

The retained local producer case corroborates this: `Divide` is a dependency of
`Guarded`, not Main; repeated `Expression` calls deduplicate. The deep cases
also report only direct edges. These observations were not used as a universal
counting premise.

## 2. Contract gates and expression-body routes

The existing three dependency tokens and two claim headers remain applicable.
The precise distinctions are:

* [`Why_Subp_Has_Precondition`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/why-inter.adb#L1639)
  tests ordinary/classwide/inherited **precondition pragmas**. Standard and
  Refine have the same ordinary test. Merely having a refinement or an
  expression body does not satisfy it. The call gate is
  `gnat2why-expr.adb:26510–26522`.
* `Has_Contracts` in `spark_util-subprograms.adb:954–978` calls `Find_Contracts`;
  the latter scans the matching `Pre_Post_Conditions` pragma chain at
  435–464. No author Pre/Post, classwide inheritance, predicate, or contract
  case is admitted here.
* The pinned frontend's [`Analyze_Expression_Function`](https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/sem_ch6.adb#L298),
  298–719, moves the expression into one generated simple return at 374 and
  a body at 383–390. The completion path rewrites the source node and moves
  existing aspects/pragmas at 456–468. The standalone path creates a matching
  declaration/body at 513–544. Neither synthesizes Pre/Post. Its additional
  expression copies at 610–665 require the excluded `Static` aspect.
* The producer generates the actual owned program body once through
  `Transform_Simple_Return_Expression` at
  `gnat2why-subprograms.adb:5809–5822`. The logical definition at 8001–8069
  is transformed in `EW_Pred` or `EW_Term` and augments a Why formula. It
  does not append a frontend Post pragma. `Post_As_Pred:5316–5354` emits a
  postcondition VC only with an actual contract location; `Checking_Of_Refined_Post`
  at 5096–5171 is similarly gated by a Refined_Post pragma, rather than
  `Has_Refinement` alone.
* `Check_Inline_Annotation:5033–5076` excludes compatible expression functions
  from the inferred-inline check; the other branch requires the excluded
  Logical_Equal annotation. Thus the automatically inferred annotation is
  not an uncounted `VC_INLINE_CHECK` route for these bodies.
* `Register_Proof_Claims:179–188` registers a user Post claim only through
  `Has_Contracts(E, Pragma_Postcondition)`. The Effects claim has one callee
  Effects token; AoRTE has callee Effects and AoRTE. The intermediate caller
  Post map entry in `Register_Assumptions_For_Call:153–154` is not itself an
  established or serialized Post claim.

No additional seven-token sensitivity allowance is needed in the successor
ledger. This is also not permission to accept Post claims or new proof rules.
The retained positives have no user Post claim/postcondition VC, and the
negative unused body fails its real return range obligation as expected.

For termination multiplicity, `Flow_Analyse_CUnit` in `flow.adb:1703–1780`
iterates owned analysis graphs and invokes `Check_Always_Terminates` at 1768
for the non-task subprogram branch. There is no ordinary/expression-body
exclusion there. The implicit-function aspect and the one-successful-record
route remain those of `spark_util-subprograms.adb:938–941` and
`flow-analysis.adb:6442–6725`. This preserves the existing per-function
allowance and mandatory actual-coverage inventory, including unused bodies.

## 3. Recursive typed actuals and result conversions

Use the **independent input-conversion allowance**, not the old sentence that
Integer actuals/components contain no comparisons. An Integer expression can
contain a call with a Boolean actual, which in turn contains comparisons and
more calls.

For each Integer actual, reserve its own preceding argument `(` or `,` and
one byte of the leftmost value atom, treating a call or indexed expression as
an atom at its prefix. The chosen byte is outside that atom's nested actuals
or index. Distinct sibling actuals have distinct delimiters and payloads;
nested actuals have their reservations strictly inside their own payloads.
Named selectors do not consume the delimiter or chosen payload byte. Thus
all Integer actuals, including the old ones, satisfy `A <= floor(S/2)`.
Reserve `2048*A = 4,194,304` additional bytes independently of the old union.
Double-counting some old conversions is intentional.

`Compute_Call_Args` transforms each scalar actual once to its formal type at
`gnat2why-expr.adb:4579–4585`; `Transform_Function_Call` computes the argument
array once at 26435–26446. The enclosing final checked conversion is
25636–25664. The existing `Insert_Scalar_Conversion` state prevents two
range checks for one selected conversion, as established by the procedure
account. Zero-formal calls have no actual conversion. Boolean conversions
remain the same-base predefined Boolean case; nominal array inputs retain
their existing identity and by-copy exclusions. Writable actuals remain bare
objects, so their separate copy-back/output charges are unchanged.

The old joint half-source bucket continues to cover ordinary roots,
comparisons, components, indices, slices and result conversions, with this
explicit recursive reservation rule: at each typed expression level treat
call heads as leaves, then account for their typed payloads separately.
An Integer aggregate component reserves its following comma/final aggregate
closer and a leftmost value-atom byte outside nested actuals. A one-byte
comparison reserves its operator and the right operand's leftmost atom byte;
nested comparisons lie in separate Boolean syntax or inside call payloads.
Boolean components/results require no component/result range reservation.
Array-index parentheses are distinct from all prefix bytes. Ordinary result
conversion reserves two bytes of `return`; an expression result reserves the
two bytes of its body-introducing `is`, outside the expression. Assignment and
declaration `:=` reservations are unchanged. These statements replace the
obsolete comparison-free explanations in the historical scalar/array account.

Arithmetic, including `abs`, stays within the shared 63-operator allowance.
Additional logical translations use nonprogram domains and do not register
another executable copy of those checks. Existing Why xor copying reuses
already registered check identities; all split/copied proof tasks still have
to succeed. The language's xor restriction must continue to propagate into
nested actuals, as required by #462.

For package filename accounting, put `T = S - 5*P`. The old ordinary record
count is `< 5*T + 189`; adding `floor(T/2)` input checks keeps it below the
already reserved `7*T + 189`. Hence the old 11,899,384-byte ordinary filename
maximum need not increase for these conversions. Reassociation filenames are
charged independently below, so this step borrows no unproved warning count.

## 4. Reassociation warning multiplicity and retained size

[`Mark_Binary_Op`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/spark/spark_definition.adb#L5911)
marks each child once at 5933–5934. At 6062–6104 it can issue a warning for
**each qualifying child edge**, for either side, when that child is an
unparenthesized operator of the same precedence class. Do not assume only the
left branch, and do not use display suppression as deduplication. In a source
syntax forest each operator occurrence has at most one parent. Charging the
warning to the child operator therefore bounds the count by all charged
arithmetic operators: `W <= 63`. The bound deliberately permits every
operator to have a qualifying parent.

The relevant marking visits do not introduce a second warning pass:

* The report-producing phase calls `Mark_Current_Unit` once at
  `gnat2why-driver.adb:884–886`. `Process_Current_Unit:686–697` visits the
  current spec and body as distinct units. Global-generation marking is the
  other branch at 795–799; `Create_JSON_File` at 1040–1046 is only in the
  non-global-generation branch. It does not concatenate the two phases'
  warnings into one retained report.
* The existing statement/declaration traversal visits each list element once
  (`spark_definition.adb:13849–13895`), and ordinary bodies traverse their
  declarations/statements at 14128–14131. Package spec/body lists are likewise
  separate at 12957 and 12840. These are static syntax visits, not runtime
  loop iterations.
* `Mark_Call.Mark_Param:6190–6191` marks an actual once, through the parameter
  iterator at 6293 and its ordinary-call invocation at 6498. The two other
  iterator invocations at 6327/6351 belong to tagged equality/access calls,
  are excluded here, and in any event return before the ordinary invocation.
  Nested calls therefore descend once into each payload.
  The callee is marked through `Mark_Entity`, whose early return at
  11846–11850 and insertion at 11888–11890 memoize each entity.
* Expression-function bodies are pulled by that memoized entity route at
  9539–9583. On encountering their generated body later, the body dispatch
  at 3871–3914 either skips the relocated duplicate position or calls
  `Mark_Entity(E)` again; it does not independently call `Mark_Subprogram_Body`
  for an expression function. The pinned frontend route above puts the
  original expression in a single return. There are no source generics,
  Static aspects, user contracts, type invariants, or predicates that add a
  copied executable expression to this selected route.
* Object initializer marking is `Mark_Object_Entity:7577–7578`, behind the
  same entity memoization. `Mark_Object_Declaration:12772–12791` does not
  separately revisit the initializer. The inherited light-expansion/explicit
  aggregate account excludes copied array component payloads. Logical
  expression-body translations do not invoke the marking warning emitter.

Warnings for dependency bodies, if visible in the current producer invocation,
still refer to source in the shared selected application and pass through the
same memoization. A warning appearing in both original unit reports is charged
in each report; the allocation is per report. This counting statement does not
relax the auditor's exact filename/owner/provenance rules.

[`Warning_Msg_N`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/utils/errout_wrapper.adb#L852),
852–918, passes this fixed message, no secondary location, and a default
`JSON_Result_Type`. It applies `Add_Default_Name` internally at 887, but
`To_JSON:651–668` emits that name only for a message placeholder; the fixed
reassociation message has none. There is no serialized name payload. It
unconditionally appends through `Add_Json_Msg` at 189.
Defaults in `errout_wrapper.ads:101–123` give empty check tree, no
entity, no trace/VC location/statistics/counterexample, trivial provenance and
unknown status. The sole variable text is `file`. `Add_Json_Msg:76–190` adds
no implicit source excerpt or other dynamic payload for this route. Main
uses `main.adb`; a selected package implementation file uses `P + '.adb'`.

The complete maximal schema under the existing `embedded_record_bytes`
serializer is **422 bytes with `main.adb`**, or **418 bytes with `.adb` before
its package prefix**, including Natural-width line/column, empty `suppressed`,
empty `check_tree`, indentation and comma/newline. Reserve the existing loose
1024-byte advisory size and independently `P` bytes for each package filename:

```text
fixed reassociation allowance          63 * 1024 = 64,512
package warning filename allowance     63 * floor(4096/5) = 51,597
```

This schema is preserved by projection: `warn_error` is not a discarded proof
tree. Its own tree is already empty. The exact #461 warning policy and pinned
association premise remain required; the capacity count does not justify
accepting any other warning or any additional suppression/justification shape.

The existing Image warning ceiling stays at two translations per occurrence.
A Main Boolean actual can contain a String/Image consumer; the one-argument
translation route above preserves one visit per enclosing executable or
immutable defining-axiom traversal. Function/procedure bodies exclude
String/Image, so expression-function logical definitions create no third
Image traversal. Why-level copying occurs after translation and does not
reinvoke the warning emitter. This uses the inherited Image source account,
not the reassociation warning's separate marking count.

## 5. Complete arithmetic and proposed test corrections

Keep the existing package hidden-write constraint `5*P + 9*K + 2*C <= S` and
all its old maxima. Functions have no writable formals or hidden state outputs.
An Integer call inside a procedure input does not add a procedure output
vertex. Keep the 32-byte routine charge: local functions still have at least
one explicit-mode formal (`function F(X:in T)return T is(0);` is 33 bytes);
zero-formal package completions also require their separate matching spec.
The explicit formal, initialization, copy-back, unused-output and metadata
counts therefore retain their old charges.

```text
historical local subprogram envelope                  49,279,744
new local dependency delta: (2048 - 819)*3*256             943,872
independent Integer actuals: 2048*2048                  4,194,304
reassociation fixed schemas: 63*1024                       64,512
successor local subprogram envelope                   54,482,432

historical package/Main per-report envelope          254,557,666
independent Integer actuals                            4,194,304
reassociation fixed schemas                               64,512
reassociation package filenames                           51,597
successor package/Main per-report envelope           258,868,079
existing allocation                                 268,435,456
remaining                                             9,567,377
```

The package's historical 254,557,666 already includes the 943,872 edge delta.
Do not add it twice. The updated local envelope would also fit the historical
64 MiB local selection, with 12,626,432 bytes remaining. Neither figure is a
bound on original unprojected proof trees, solver input size, stack, or peak
process memory.

Suggested minimal `tests/test_capacity.py` changes:

1. Add `maximal_reassociation_advisory()` with the complete schema above and
   assert its embedded Main size is 422 and at most `FLOW_RECORD_BYTES`.
   With `file='.adb'`, assert 418; adding a legal `P`-byte ASCII prefix adds
   exactly `P` bytes. These assertions check the source-derived serializer
   shape, not producer multiplicity.
2. Add `63 * FLOW_RECORD_BYTES` once to `main_envelope()`. Its expected value
   becomes **31,886,848**. This also covers call-free arithmetic chains.
3. In `subprogram_envelope()`, set the independent dependency-edge ceiling to
   `SOURCE_BYTES // 2`; add an independent input conversion term
   `(SOURCE_BYTES // 2) * MAIN_RECORD_BYTES`. Preserve the separate writable
   actual/copy-back terms. Expected value: **54,482,432**. Rewrite the comment
   that currently depends on five-byte whole call statements.
4. In `package_envelope()`, remove `extra_edges` because its updated
   `subprogram_envelope()` already carries the full half-source edge ceiling.
   Add `63 * (SOURCE_BYTES // 5)` for warning filenames. Keep `hidden`,
   `names`, `ordinary_prefixes`, `metadata_prefixes` and package outer
   `METADATA_BYTES` unchanged. Expected value: **258,868,079**.
5. Preserve runtime/null bounds, existing maximum-product/schema checks,
   configured allocation assertions and projection boundary coverage. No
   extra expensive proof run follows from this arithmetic-only proposal;
   the primary owner still runs the applicable focused test and includes
   actual-source/compiler/report-policy changes in the shared checkpoint.

Update the scalar-functions/procedures/package accounts with a dated #444
successor link or subsection; preserve historical numbers as history. Correct
the obsolete claims about comparison-free Integer components/actuals, statement
length bounding all function calls, and ordinary return keywords being the
only result-conversion reservation. The new account must state per-report
projection and the separate E2 boundary.

## 6. Remaining assurance boundary and inspected identities

The retained #464 cases confirm original-body coverage, ordinary/expression
termination witnesses, direct dependency deduplication, no observed user Post,
and the unused narrowing-return failure. They do not prove the source-bound
ledger. The matched guarded expression case adds 27 defining axioms and shows
one CVC5 step-limit followed by a successful Z3 attempt. Neither the small
retained report nor truth of its defining equalities establishes physical
search completion for every admitted source. The enriched-context, visible
refinement, split-goal and actual-source correspondence/applicability work
identified by E2 remains with #464; this capacity result does not close it.

No specific producer-count or retained-schema join above remains unresolved
for the stated grammar and pinned routes. Delivery still needs the primary
owner's review of the actual final grammar/source and the proposed doc/test
updates, in addition to the separately required complete assurance. A change
to those routes or allowed syntax reopens the affected source-count premise.

Additional pinned files were fetched with read-only HTTPS GET and inspected
in memory. No fetched source was installed or treated as an executable/binary
attestation. The untruncated upstream tree was consulted; the driver and
subprogram-utility Git blobs match the prior design's recorded identities.
Retained producer gzip files match their existing documented decompressed
identities. Useful new/confirmed SHA-256 identities are:

| Pinned source | SHA-256 |
| --- | --- |
| `src/flow/flow_utility.adb` | `822c171fc085df6148d2bb6cb73fb7b412265e4c5d275a9aa13c747522251dcc` |
| `src/flow/flow_generated_globals-partial.adb` | `08963035e528042e506613927bd8065cd8ca724a2ae32c1a012e920de3fc9abd` |
| `src/flow/flow_generated_globals-phase_1.adb` | `4f3ce67285caa4443b6e82a33bfe1b9964de9087dbf4532842c61caa7a330753` |
| `src/flow/flow_generated_globals-phase_2.adb` | `b4ac652e535a98d65f558cfb2d362a7b2a86478fba9012e7ae8c63b1679bf5bb` |
| `src/flow/flow.adb` | `599a3320977ab9ed7ea36e9d2566810d9e0d377879b20c83e82facf964636e37` |
| `src/why/gnat2why-driver.adb` | `b3a37440a935dd9e4c8840c41807b0894a4ad710c63ceb9d344a3db804ebe304` |
| `src/why/why-inter.adb` | `68844f25581617906e556817a63bfdb8f1ae425f91fb532f844f64eda221fc84` |
| `src/spark/spark_util-subprograms.adb` | `71997913be88d419f583db2c8b51fdc8f38b0285f9c9234cade9033296ac17d6` |
| `src/utils/errout_wrapper.adb` | `d117c09ba360c274d453dbfb90c6cc61b5ff6c008b75f97abddab15442579a20` |
| `src/utils/errout_wrapper.ads` | `48cb7c655e97be52d736f0b45a3ebd5458ba17978adee784f3b6a10a6076d72d` |
| GCC `gcc/ada/sem_ch6.adb` at `6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea` | `4dbe4ecbf943e6d2fef4fb90882da7c8570752c46c05c682a3e2beba955d7089` |

`gnat2why-driver.adb` Git blob:
`708ab033941bcd831ff59b61796b9dad1f388783`.
`spark_util-subprograms.adb` Git blob:
`3bb4e1416e46f9b5828fe07fe098e7019fb1c5e3`.
