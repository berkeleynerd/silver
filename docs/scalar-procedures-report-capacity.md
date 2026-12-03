# Scalar procedures: producer and report capacity

The [#444 successor account](scalar-expression-calls-report-capacity.md) extends
this historical combined bound to nested typed function calls and ordinary
operator chains. It preserves the writable-actual and hidden-output charges;
the five-byte procedure statement remains a valid bound for procedure sites,
but no longer bounds all function occurrences. The
[December 3 checkpoint](scalar-expression-calls.md#delivery-assurance-and-validation)
retains successful checks on its recorded inputs; the subsequent
[external-review procedure-output proof repair](reviews/review-c266f90cd0-gemini-response.md)
and repaired complete-assurance checkpoint remain pending.

Feature-local account for [#370](https://github.com/berkeleynerd/silver/issues/370),
prepared 2026-11-09 and retained for the validated delivery. The
[independent capacity review](reviews/review-scalar-procedures-capacity-a7044d6f45.md)
accepts the source-derived envelope under the existing producer premises.
The [delivery account](scalar-procedures.md#delivery-assurance-and-validation)
records complete implementation/proof checks, applicable regressions and closing
review; this storage argument alone does not establish feature assurance. This extends the
[scalar-function account](scalar-functions-report-capacity.md) with the same
4,096-byte source limit, shared operator budget and pinned producer. It selects
a 64 MiB retained Main report allocation, without starting the deferred general
capacity work.

## Producer and initialization

The SPARK source revision remains
`42554fc241fcd1fdf08d3a2feccb3f86912acbc0`. Applications with local functions or
procedures use the existing `--no-inlining` route on unchanged author source.
Every declared subprogram, including an unused one, receives full analysis.
Earlier-only calls and finite loops provide the language's termination argument;
the report policy preserves exactly one implicit termination witness per
function. This producer emits no corresponding procedure termination witness.

Each admitted `out` formal instead has one successful `UNINITIALIZED` flow
record: severity `info`, `how_proved = flow`, the owning procedure entity, and
the exact source-name message `initialization of "Name" proved`. This is a
proved initialization record, not an advisory or permission to omit a safety
check. An `in out` formal does not require this output-initialization witness.

The producer basis is broader than the positive probe:

- `flow-control_flow_graph.adb:8467` iterates every analyzed formal;
  its scalar-formal route at 1506–1635 maps an out parameter to `Mode_Out`
  and constructs its initial and final vertices.
- `flow-control_flow_graph-utility.adb:905–978` marks its initial vertex
  uninitialized and supplies the exported final use. `flow_types.ads:68`
  includes `Mode_Out` among exported modes.
- `flow-analysis.adb:3240–3397` collects successful initially uninitialized
  objects in `Local_OK`, includes those exported uses in `Used`, and emits
  once per member of `Local_OK` minus `Local_NOK`. Its local-info filter at
  2760–2794 does not exclude a source out formal.

The admitted scalar fragment excludes relaxed initialization, discriminants,
tags, array-valued formals and exceptional-only execution. Its mandatory
source-written initialization prefix establishes initialization on every path.
Thus the source-derived procedure/formal inventory can require each witness
exactly once, including in unused procedures. The existing projection discards
`check_tree` in flow/proof records; initialization classification consequently
uses the preserved owner, rule, message and result fields, without examining
that discarded tree.

## Unused writable outputs

The native application run `20261110T020944-cc6817edf6a4` exposed an omitted
advisory: `"T" is set by "Sum_And_Diff" but not used after the call`. The
producer at `flow-analysis.adb:1940–1984` visits an ineffective call output,
selects its actual target and direct callee, and emits exactly that warning
with tag `INEFFECTIVE`. Access-to-subprogram calls omit the callee, but are
excluded from Silver. Writable actuals here are bare scalar names.

`flow-control_flow_graph.adb:7021–7048` constructs one output-view vertex
per writable scalar actual, and `flow-analysis.adb:1844–1854` visits each
vertex once. Direct callee names retain their declaration spelling through
`flow_types.adb:959–997` and `flow_error_messages.adb:4446–4600`; the
classifier therefore uses that exact source spelling, even if a call uses
different letter case.

This message reports an unused copied-back value, not failed initialization
or an unproved safety obligation. Both auditors require its exact message
shape, a source-declared procedure callee, a valid bare target identifier,
and the existing application flow-warning provenance. The separate successful
initialization witnesses and every safety obligation remain required. The
[failed application packet](evidence/scalar-procedures-20261109/unused-output-advisory/README.md)
retains the diagnosis; the fixture is kept to exercise the repaired path.

## Input and copy-back checks

`Compute_Call_Args` in `gnat2why-expr.adb:4393–4590` translates each actual once.
The out route at 4527–4550 uses `EW_Pterm` for its scalar input conversion;
the in/in-out route at 4579–4585 transforms the input using the formal's
expected type. Integer input conversions retain the function account's
two-byte source reservation: preceding argument delimiter plus one value-token
byte. Boolean conversions remain same-base predefined Boolean conversions.

The mutable-formal route at 4733–4774 calls `Compute_Store` once per writable
actual. `Compute_Store` at 8311–8355 calls `Reconstruct_Actual_From_Item` with
`No_Checks => False`, whose Regular branch at 14944–14971 performs one checked
conversion. The selected writable actual is a bare scalar name;
it has no component reconstruction, index, slice, tag, validity or predicate
checks. The native source investigation identifies this reconstruction as the
sole checked scalar copy-back conversion. `New_Assignment` at 12347–12366
skips `Shift_Rvalue` for a bare identifier and uses an `EW_Pterm` conversion;
its Regular branch at 12405–12413 adds only the direct assignment.
`why-gen-expr.adb:1621–1657` dispatches the checked conversion once to
`Insert_Scalar_Conversion`. That helper's `Range_Check_Applied` state prevents
steps 3 (2750–2768) and 5 (2804–2823) from both emitting a range check. Its
nonmodular `Do_Range_Check` route at 2352–2389 makes one `New_VC_Call`.
Each selected writable actual therefore contributes at most one additional
range-check record; Standard.Boolean can require none.

Initialization-prefix assignments and ordinary procedure-body expressions use
the existing assignment/arithmetic reservations. The closed bodies add neither
array declarations nor array writes, so they do not increase the inherited
nested-array advisory multiplier. Safety and automatic discharge still need
their complete semantic, actual-source and native proofs.

## Formal dependence advisories — repair #391

The pinned `flow-analysis.adb:850–1034` visits final export vertices and emits
`INOUT_ONLY_READ` / `"NAME" is not modified, could be IN` for an unwritten
scalar `in out` formal. `Collect_Imports_And_Objects` at 1227–1239 collects
effective imports from their dependence paths to final uses;
`Warn_On_Ineffective_Imports` at 1372–1445 emits `UNUSED_INITIAL_VALUE` /
`unused initial value of "NAME"` once per member of the ineffective-import
set. Its caller at 1558–1560 subtracts effective, suppressed and unused objects.
These are dependence advisories, not failed checks or replacement evidence.

Both auditors bind these two rules to the exact declared local owner and formal
spelling, never Main. `INOUT_ONLY_READ` requires a procedure `in out` formal;
`UNUSED_INITIAL_VALUE` requires procedure `in`/`in out` or function `in`.
Both require warning severity, flow provenance, `main.adb`, positive location,
and no suppression or justification. Columns and record order are irrelevant.
The existing `UNUSED_VARIABLE` and unused-copy-back classifications, function
termination witnesses, procedure output-initialization witnesses and all safety
checks remain unchanged.

An unwritten scalar `in out` formal retains its initial value at its final
export, making that import effective, so it cannot also receive
`UNUSED_INITIAL_VALUE`. Each formal therefore receives at most one of the two
new records. It can receive both `UNUSED_VARIABLE` and `INOUT_ONLY_READ` when
unmentioned: the former retains its inherited flow-record/name charge, and the
latter receives the new separate charge below. Do not collapse those two records
into a single allowance. The scalar-function case of unused initial value was
already admitted before procedures and is repaired by the same policy addition.

## Conservative retained storage

Let `S = 4096`. Functions and procedures jointly consume more than 32 disjoint
source bytes per declaration, so their combined entity count is at most
`floor(S/32) = 128`. A procedure call can be as short as `P(X);`, giving at most
`floor(S/5) = 819` local calls, including the longer function-call assignments.
The earlier entity, coverage, claim-header and timing allowances therefore
remain sufficient for both kinds together. The dependency allowance grows from
512 to 819 calls. It still charges three deduplicated Effects/AoRTE tokens per
call edge, without any author postcondition.

Each writable actual consumes its own preceding `(` or `,` and at least one
identifier byte. Independently allow `floor(S/2) = 2048` copy-back records at
2048 bytes each. Each explicit-mode formal, including its preceding `(` or
`;`, consumes at least seven disjoint bytes (`(X:in T`); an `out` formal is
longer. Allow `floor(S/7) = 585` initialization records at 1024 bytes each, plus
`2*S` bytes for their source-name payloads. This deliberately overcounts
non-output formals and does not rely on fitting initialization into an older
flow-record allowance. The record schema allowances are inherited from the
[retained-data account](report-capacity.md#retained-data-envelope), and the
capacity tests serialize these record shapes.

Separately reserve one unused-output advisory per writable actual, at most
`S/2 = 2048`, each with 1024 schema bytes. Target-name payloads are bounded
by their disjoint actual spellings, totaling at most `S`. Deliberately allow
a full `S` bytes of callee name in every message, even though that spelling
also consumes the source budget. This adds `2048*1024 + S*(2048+1)` bytes;
it does not depend on fitting these diagnostics into an older flow allowance.
The producer's ordinary source-message deduplication prevents repeated runtime
loop iterations or repeated visits to the same call/output from multiplying
this source-site count.

For the new formal advisories, independently reuse the minimum seven-byte
explicit-mode formal reservation `(X:in T`, including its disjoint opening
delimiter. At most `floor(S/7) = 585` formals contribute one new record each.
Reserve 1024 schema bytes per record and a further `S` bytes for their exact
formal-name payloads: each name appears once in its record and the declaration
name spans are disjoint. Ada identifier bytes need no JSON escaping. This gives
`585*1024 + 4096 = 603,136` additional bytes, independently of the older flow
allowance and the separate output-initialization/copy-back charges.

```text
previous function envelope                       33,149,440
additional dependency tokens: (819-512)*3*256         235,776
copy-back records:             2048*2048           4,194,304
output initialization:         585*1024              599,040
output-name payload:           2*4096                  8,192
previous procedure envelope                      38,186,752
unused-output records:          2048*1024           2,097,152
unused-output name payload:     4096*(2048+1)       8,392,704
previous combined envelope                       48,676,608
formal dependence advisories:   585*1024              599,040
formal-name payload:            4096                    4,096
combined envelope                                49,279,744
selected allocation:           64*1024*1024       67,108,864
headroom                                         17,829,120
```

The shared file-reader bound must cover the same retained report domain.
Runtime and null reports retain their 262,144-byte domains. This is a storage
argument under the pinned producer premises, not a solver-time, stack or peak
memory promise. The complete original reports remain retained; only the
already unaudited proof-tree metadata is omitted by the streaming projection.

## Inspected sources and corroboration

| SPARK source | SHA-256 |
| --- | --- |
| `src/why/gnat2why-expr.adb` | `750ed73091af62c0b522077c2e59e10f496b91a4bee323b3b822fba15094dd14` |
| `src/why/why-gen-expr.adb` | `9891d54331f76713685fce8f21501d549485a46c35593ac68ba572c9f0f5a432` |
| `src/flow/flow-analysis.adb` | `10dab62c866ca03c5fd9dfefc2f70ea348797f18fb4703ffa69be1ceb9ff9c94` |
| `src/flow/flow-control_flow_graph.adb` | `d6d903a8f15e645e1de51c2b74c8b61288885b34c88e9b2ac1f5469a801684b7` |
| `src/flow/flow-control_flow_graph-utility.adb` | `a1a7024b4b54a05995e3be0fe4312a7a144da006ab0a07a703ceb705be158c29` |
| `src/flow/flow_types.ads` | `93e58772bb49cf2a71152a3e67b6a301a8c490600889d29b05d0eadd4b15cded` |
| `src/flow/flow_error_messages.adb` | `b4ac784251b8cd4ea82dddabbc5e75edb2d0c2e838a7e4fc838461f23b06b7b9` |
| `src/flow/flow_types.adb` | `8e123ecb1fe31bed685cc087caa458876f60ee6c6c5cdcc529bdd55fd9ec0cf9` |

The selected native mechanism probe `20261109T231302-69a3623a0c2e` passed
75 checks. Its mixed functions/procedures report has six successful output
initialization records and one function termination record. Negative probes
for narrower copy-back and an unsafe unused body failed as intended. The
[producer packet](evidence/scalar-procedures-20261109/native-probes/README.md)
retains their source and reports. These mechanism probes preceded the finished
compiler and do not establish compiler admission or feature completion.

The native investigation selected GPT-6 Astra / Max. The lead prepared this
account from its source inspection and the existing capacity records. Live
runtime settings are not independently exposed. The subsequent independent
capacity review and complete delivery evidence are linked above. Historical
probes retain their exact input scope; they are not substituted for the final
compiler/source checks or record-size and boundary regressions.

## Named scalar associations — #392

The [association producer inspection](evidence/named-scalar-arguments-392-20261117/producer/README.md)
connects the existing call translation and flow vertices to GNAT's formal/actual
iterator. It visits payload expressions in formal declaration order even when
the author writes named associations in another order. Each actual still has
one selected formal and follows the same scalar conversion, copy-back and flow
routes. Selector labels are not extra evaluated expressions or output vertices.
No new report class or record multiplicity follows from named notation.

The source-byte reservations above remain valid without a new term. Each actual
still has a distinct preceding `(` or `,` and at least one payload token byte;
its selector and `=>` add source bytes without replacing either reserved byte.
No defaults or omitted actuals are admitted. Five bytes still lower-bound a
procedure call, seven bytes still lower-bound each explicit-mode formal, and
formal declaration spans and per-call callee names retain their existing charges.
Therefore the combined retained-report envelope stays **49,279,744 bytes**, with
**17,829,120 bytes** of headroom in **67,108,864 bytes**. Producer observations
corroborate the account. The
[capability record](named-scalar-arguments.md#delivery-assurance-and-validation)
links the complete native and Lean/actual-source results, passed complete suite
and independent closing review. The numerical envelope
and producer premises above are unchanged.
