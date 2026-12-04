# Independent #444 / #465 retained-report capacity review

2026-11-30. **No material capacity finding.** The source-derived successor
envelope is sufficient for the stated expression-call grammar under the
existing pinned producer premises. Independent arithmetic reproduces
**258,868,079 bytes per package or Main report**, leaving **9,567,377 bytes**
in the existing 268,435,456-byte allocation. This review does not close
#464/E2, actual-source correspondence, implementation assurance or delivery.

## Target and method

The primary targets are [the closure account](../evidence/scalar-expression-calls-444-20261130/capacity/source-account.md),
[its predecessor](../evidence/scalar-expression-calls-444-20261130/capacity/expression-call-capacity-design.md), and the draft
`tests/test_capacity.py` changes in `tmp/named-array-parameters-410`.
I also read its intended `docs/scalar-expression-calls.md` scope, the inherited
scalar/function/procedure/array/package capacity ledgers, root `AGENTS.md`,
`oracle.md`, and the relevant workflow guidance. At the final state check the
feature worktree HEAD was `69bd63968964d2f13d1b91fb206cb9b9f94aedca`;
`git diff 67a4db6f188bb69a15f82224282125ef892ae693 --stat -- src` was empty.
The new capacity document and historical-account links were still drafts.

The review category required by project policy is GPT-6 Astra / Max. Live
model/effort telemetry and token/cost totals are not independently exposed to
this subthread. Inspection ran on Linux x86_64, with observed affinity CPUs
0–7. I ran bounded reads and independent Python arithmetic/schema calculations
only: no repository test, build, producer, native proof, Lean proof or managed
compute job. No existing run was interrupted. I changed only this scratch
review, posted nothing to GitHub and made no CLI-memory or goal update.
The subthread harness goal query returned no goal.

Original producer sources were read from the retained November 7 and 22 gzip
files. Additional files were fetched with read-only HTTPS GET at the exact
SPARK revision `42554fc241fcd1fdf08d3a2feccb3f86912acbc0`, and the GNAT
frontend at GCC revision `6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea`.
The fetched hashes reproduced the closure account's identities for
`flow_utility.adb`, generated-globals partial/phase-1/phase-2, the driver,
`why-inter.adb`, `spark_util-subprograms.adb`, both `errout_wrapper` files,
and GCC `sem_ch6.adb`. These source reads retain the established tool premise;
they are not a binary attestation.

## Independent challenges and conclusions

### Recursive actuals and disjoint source reservations

The old assertion that Integer actuals or components contain no comparisons
cannot support this extension. An Integer-valued application can contain a
Boolean actual with comparisons and further calls. The independent conversion
allowance repairs that issue without requiring input conversions to share the
old union's bytes.

For an Integer actual, its own argument-opening `(`/`,` and a byte of its
leftmost value atom are distinct from every nested actual's corresponding
pair. In particular, stop at a function or indexed prefix: its head lies
outside its payload or subscript. Named selectors add bytes without replacing
the argument delimiter. This proves the independent `A <= floor(S/2)` count
for arbitrary permitted nesting, rather than merely for a fixed call depth.

I separately challenged the old union after removing input conversions from
its responsibility. Assignment/declaration `:=`, index parentheses, slice
syntax, and ordinary `return` or expression-body `is` remain outside the
relevant child payloads. An Integer aggregate component uses its following
separator and first atom byte; any comparisons it contains occur inside a
typed call payload, outside that first byte. Boolean components/results need
no conversion reservation. For a one-byte comparison, the right subtree's
leftmost atom byte is distinct from the right-subtree bytes selected by its
descendant comparisons; a function prefix again stops descent before its
actuals. Two-byte comparison operators need no value byte. These reservations
continue recursively inside each call payload. No collision requiring a
larger ordinary-site term was found.

The actual translation supports one formal conversion per actual:
`gnat2why-expr.adb:4579–4585` transforms to the formal type, the function call
constructs its argument array once at 26435–26446, and the enclosing conversion
is at 25636–25664. The final route is restricted to program-domain checks;
Boolean same-base and identical nominal-array inputs retain the inherited
exclusions. Writable actuals remain bare scalar objects, preserving the
separate copy-back allowance. Owned expression-function returns use
`Transform_Simple_Return_Expression` at
`gnat2why-subprograms.adb:5809–5822`; logical copies use `EW_Pred`/`EW_Term`
at 8005–8057. I found no additional program-domain body translation in those
selected routes.

### Direct edges, contract gates and metadata

The direct-edge argument is supported by the producer, not inferred from a
small observed call graph. The decisive joins are:

* `flow_utility.adb:329–367,627,653–659` includes the called entity and descends
  through actual syntax. It does not traverse the callee body here.
* `flow-control_flow_graph.adb:9049–9068` inserts those entities into
  `FA.Direct_Calls`, explicitly excluding inlined-body occurrences.
  Primitive equality at 9133–9157 introduces no new user callee for the
  admitted predefined scalar/nominal-array types.
* `flow_generated_globals-partial.adb:503–519,2061–2071,2709–2711` copies and
  serializes direct calls independently of proof dependencies, including
  the compatible expression-body route. Phase 1 at 152–158 serializes that
  set; phase 2 at 1881–1900 deserializes it without adding a closure.
* I searched every `Direct_Calls` occurrence in phase 2. Its only map write
  is that deserialization; `Generated_Calls:525–542` returns precisely this
  map, whereas the transitive graph is separate.
* `gnat2why-driver.adb:1087–1114` passes that result to the assumption builder.
  `gnat2why-assumptions.adb:88–101,133–156` serializes established claims and
  unions dependency sets.

Therefore each additional user edge can be charged to a source callee head.
Two-byte windows starting at distinct callee identifiers cannot overlap:
adjacent identifier letters would be one token. This includes nested calls
and zero-formal package names. The `S/2` edge count is independent of the
package hidden-output inequality, so it does not consume that inequality's
procedure-semicolon reservation a second time.

The frontend expression-function route moves the expression into one return
node (`sem_ch6.adb:374–390`), rewrites the completion or creates the separate
declaration/body (`456–468,513–544`), and moves existing aspects/pragmas.
Its extra expression copies at 610–665 require the excluded `Static` aspect.
There is no Pre/Post synthesis in this selected route. Correspondingly,
`Has_Contracts` and `Find_Contracts` inspect the pragma chain
(`spark_util-subprograms.adb:435–464,954–978`), and
`Why_Subp_Has_Precondition:1639–1651` does not treat a refinement or an
expression body alone as a precondition. The call check is gated by that
predicate at `gnat2why-expr.adb:26510–26522`.

The logical result equality at `gnat2why-subprograms.adb:8001–8069` is not
an added frontend Post pragma. `Post_As_Pred:5316–5354` and
`Register_Proof_Claims:185–188` retain their actual-contract gates;
`Check_Inline_Annotation:5033–5076` excludes compatible expression functions
from the inferred-inline check. The temporary caller Post entry in the
assumption map is not an established serialized claim. Thus the old two
headers and three tokens per direct edge remain sufficient; the predecessor's
seven-token sensitivity term is unnecessary for this grammar.

One source routine still contributes one unique owned entity. A local
expression function has a mandatory explicit-mode formal and exceeds 32
bytes; a shorter zero-formal package completion also requires its separate
specification. Functions create no hidden writable output. I found no new
routine-count, formal-count or hidden-state-product term.

### Reassociation warnings and their serialized payload

`Mark_Binary_Op:6062–6104` can warn on either qualifying child, so a bound of
one warning per parent would be wrong. Charging each warning to the child
operator is sufficient: each occurrence has one parent and all eligible
arithmetic occurrences fit the shared 63-operator budget. This argument does
not depend on display suppression or message deduplication.

I checked the paths that could mark that child twice. The driver's report
branch invokes marking once (`884–886`); global generation is a separate
branch and does not call `Create_JSON_File` (`795–799,1040–1046`). Statement
and declaration lists traverse each item once. Calls mark actuals through
one ordinary parameter iteration (`spark_definition.adb:6191,6293,6497–6498`).
Expression bodies are reached through `Mark_Entity` and its body route
(`9539–9583`); the entity is inserted before recursive work and later calls
return early (`11846–11850,11888–11890`). The generated-body dispatcher
(`3871–3914`) either skips its relocated position or uses that same memoized
entity route. The other direct body-marking sites concern excluded stubs,
tasks or entries. Object initializers are behind the same entity memoization
(`7577–7578`), and `Mark_Object_Declaration:12772–12791` does not remark them.
I found no multiplicity factor beyond one for the stated syntax and inherited
light-expansion/explicit-component premises.

The warning's JSON payload is fixed except for its source filename.
`Warning_Msg_N:903–916` uses default `JSON_Result_Type` fields;
`Add_Json_Msg:76–190` adds no source excerpt, trace, VC location, statistics,
entity or secondary location for this route. Its own check tree is empty,
so the projection's retention of `warn_error` does not introduce an unbounded
tree. A possible subtlety is resolved by `To_JSON:651–668`: although
`Add_Default_Name:63–69` attaches a node internally, message arguments are
serialized only when the message contains a placeholder. This fixed message
has none. There is consequently no serialized source-name payload.

Independent serialization gives 422 bytes with `main.adb`, and 418 with
`.adb` before a package prefix. An 819-byte ASCII prefix adds exactly 819
bytes. The chosen `1024 + P` allowance therefore covers each record. Its
filename charge is one `P`, not the two filenames of some proof/flow records.
This says nothing new about which warning provenance or source owner the
auditor may accept.

The inherited Image count remains applicable: Main actuals can contain its
existing String/Image consumers, but routine Boolean conditions exclude
String/Character/String-length/validity predicates and routine bodies exclude
String/Image. The new expression-function logical translation cannot add a
third Image traversal. The inherited copied-Why-task argument still requires
all tasks to succeed and the source xor restriction to propagate through
nested actuals.

## Independent arithmetic and draft-test assessment

Using constants directly, without importing or running the test module, I
recomputed:

| Quantity | Result |
| --- | ---: |
| Shared Main proof-record count | 5,689 |
| Updated Main arithmetic bucket | 31,886,848 |
| Updated local-subprogram envelope | 54,482,432 |
| Hidden schema/filename maximum, at `P=17,K=223,C=1002` | 179,203,692 |
| Ordinary filename maximum, at `P=412` | 11,899,384 |
| Package/Main envelope | 258,868,079 |
| Remaining allocation | 9,567,377 |

The additional Integer input records do not invalidate the ordinary filename
maximum: with `T=S-5P`, the inherited count is below `5T+189`, and adding
`floor(T/2)` stays below the reserved `7T+189`. Warning filenames are
charged independently. The new common dependency term already includes
the old package edge increment; removing `extra_edges` prevents double-counting.

The draft `tests/test_capacity.py` implements these terms and expectations
correctly. Its warning-schema `<=1024` assertion checks the chosen fixed
allowance. Exact 422/418 and prefix-growth assertions would make the field
account more explicit but are optional precision, not a capacity blocker.
No numerical, allocation or report-policy fix is required before committing
this capacity documentation/test change.

One small source-account wording correction is appropriate: describe **no
serialized name payload**, and cite `To_JSON:651–668` alongside
`Warning_Msg_N`, rather than implying that no default name is attached
internally. The draft summary should also call the return node generated by
the frontend, preserving the distinction from the author's original
expression-function source. Neither correction changes the envelope.

The brief reports three arithmetic/schema methods passing in
`20261130T171827-0363a6a5fed7`. The earlier broad selector
`20261130T171801-04204e30e7a8` remains failed because two compiler-dependent
methods had no binary. I did not rerun or independently certify those managed
tests and make no full-suite claim.

## Remaining boundary

This is an independent source/producer-shape assessment for the intended
bounded grammar, not a proof of the producer or a claim that the full grammar
is implemented. Final #465 applicability must bind these premises to the
actual accepted source grammar, including recursive xor/array-read
restrictions, shared source/operator accounting, body coverage and original
unit provenance. The 256 MiB figure bounds each projected report only.

#464/E2 still has to establish automatic completion for every admitted
combination under the actual proof recipe. In particular, the logical
expression-body equalities and visible refinements enrich proof contexts;
small retained reports, true equalities and successful examples do not prove
that the physical prover portfolio completes all required split/copied tasks.
The retained guarded-expression timing/step-limit observation keeps that
question concrete. Capacity closure supplies no permission to narrow result
or input domains, ignore unused bodies, suppress an obligation, infer
language membership from a solver run, or substitute different source.
Complete native Bronze/Silver, Lean and actual-source correspondence remain
separate requirements.
