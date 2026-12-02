# Assembled scalar-endpoint review — 2026-12-02

Claude Fable 5.2 Max independently reviewed the unfinished #444/#470 proof chain
at `6d588e1e80b63d30bd536dd8c8ff02bcff791082`. This packet supports the current
#444/#465 delivery; it does not claim feature completion or merge readiness.
The [report](report.md) is retained verbatim, with its original finding wording,
inferences, read-only limits and disclosed validation tasks. The lead's assessment
below accepts three proof repairs; their implementation and validation remain
pending.

Managed run `20261202T172548-96db0d071f81` launched the reviewer at
17:25:54.868450 UTC and finished at 17:45:55.164602 UTC on 2026-12-02
(1,200.245753 seconds elapsed). The selected settings were
`claude-fable-5-2` / `max`; the [activation response](activation.json) confirms
both settings, and the [terminal metadata](result.json) reports only that model.
The launcher reserved one worker and pinned the reviewer to guest CPU 5. The
review used 107 Read, 11 Glob and 45 Grep calls, returned successfully, and
spawned no agents. No build, proof, test, experiment or publication was performed
by the reviewer.

The terminal result reports $15.945033 USD (list-cost basis). Its `modelUsage`
counters report 12,382 input, 122,507 output, 12,619,365 cache-read and 526,601
cache-creation tokens, including 66,236 thinking tokens. The separately reported
`usage` counters differ and are also retained in `result.json`; this packet does
not infer a reconciliation or compare reviewer quality from token counts.

## Assessment and repair plan — 17:55 UTC

These headings reproduce the report's wording. Two independent Astra Max
subthreads checked the consequential claims against the source and earlier
physical-library review. The dispositions below are the implementing team's
assessment, separate from the unchanged external report.

| Report finding | State |
| --- | --- |
| 1. Medium — acceptance and reading are model-table evaluations; workers attach only site-wise and only on accepted sources | Confirmed. Required before delivery: propagate physical callback agreement through the source-selected scanners and public acceptance/reading endpoints. |
| 2. Low–Medium — `Execution.primitive` is an ungated direct model equality | Confirmed boundary omission. Primitive import lemma passed; integrated source repair is `e627c53363`. Generic/current consumers remain pending. |
| 3. Low — residual over-quantification in the F1 domains *[partly inference]* | Confirmed representation-domain excess; no new inconsistent contract or false theorem demonstrated. Representation helpers and raw/default frame checks passed; physical consumer propagation remains pending. |
| 4. Low — linked review evidence is absent | Confirmed review-snapshot omission; the packet already exists in delivery. Preserve both packets together and supply that context to follow-up review. |

The report's proposed claim-scoping and boundary-document alternatives are
reviewer recommendations, not adopted changes. The Oracle guarantees and the
requirement for actual source correspondence remain in force; a model-only
result or weaker wording does not replace required proof.

For finding 1, `CheckedTrace` currently follows the canonical machine and its
site predicate proves actual worker return agreement, including failed operands.
That alone does not rewrite the enclosing caller evaluator or its selected
return. The repair must use the source-tree evaluators with physical callbacks,
cover dispatch alternatives and connect their actual acceptance to the same
reading. Merely weakening the documentation would leave required correspondence
unfinished. Existing traces, declaration histories and callback seams are the
intended proof inputs; no new per-program answer premise is authorized.

For finding 2, the earlier review explicitly allowed moving the primitive
equality under `Execution`, which explains the current form. It is compiler-wide,
not a hidden per-program desired answer. The existing theorem is
`Predicate.Native.Libraries.scalar_primitives` (including `Libraries`); the
repair supplies its source interpretations and callee links for the same worker
family instead of assuming its conclusion directly.

For finding 3, an execution mask such as `(1, 0)` is representable by Ada even
when it is not a valid name. The repair therefore uses subtype bounds, not
unconditional `ValidContext` or name validity. Formal names and watched spans
are compared rather than returned as scalar bounds/cursors; no contradiction
was found, but native interpretation alone does not justify behavior on their
impossible mathematical extensions. Pure model algebra can retain its larger
domain. Actual native call sites must establish the representation bounds
without adding a Silver source restriction.

These repairs stay within #470/#465. The existing source-validation run keeps
its frozen inputs while the repairs are developed separately. Focused checks,
current source facades, the complete Lean audit and final independent delivery
review remain required. No additional native solver run is selected solely for
these Lean changes. The live lead settings and total team cost are unavailable;
proof subthreads are selected Astra Max and archive collection used Sol High.

## Earlier review packet and snapshot context

Finding 4 accurately describes the reviewed integration snapshot: its tree at
`6d588e1e80` contains no
`docs/reviews/review-scalar-physical-library-20261202/` directory. The earlier
[physical-library packet](../review-scalar-physical-library-20261202/README.md)
does exist in the delivery worktree and is retained in delivery history at
`65ec3f6eeb10e5f3201dc52aa79d5a4c9a1e9cfe`. It was omitted from the reviewer's
integration snapshot. The reviewer therefore assessed F1/F3 from the prompt,
as stated in the report. This evidence limitation does not dismiss findings
1–3 or establish that the earlier findings were fully repaired.

## Retained evidence

- [Prompt](prompt.md): exact requested scope and disclosed validation status.
- [Launch](launch.json) and [activation](activation.json): selected and applied
  model/effort, tool restrictions and CPU affinity.
- [Result metadata](result.json): completion, tool counts, timing, usage and
  cost, extracted without duplicating the report or per-iteration usage.
- [Manifest](manifest.json): reviewed commit, managed run ID, file sizes and
  SHA-256 identities for retained files and original source artifacts.

The original `stream.jsonl` is 2,825,261 bytes and remains in the launch scratch
directory; its hash is retained rather than copying the full transcript. The
original `exit.json` hash is also retained. Its duplicated report text,
per-iteration usage and credential-expiry metadata are omitted from the compact
result record. The report was checked against the terminal result text, and
the copied report, prompt, launch and activation files retain their source
bytes. No proofs or tests were run to create this archive. Validation listed in
the review remains tied to its actual target; this archive makes no claim about
subsequent proof or native runs.


## Focused repair progress — 18:18 UTC

Finding 2's narrow implementation is `da2fae8c78` (delivery `e627c53363`).
It checks the existing `Skip_At` and `Name_After` Static postcondition headers,
uses one interpreted lexical table for their result trees, and uses one
interpreted scalar-expression table for both lookup forms and `Read_Reference`.
The primitive meaning is then a proved consequence, consumed only after the
selected source gates. The implementing review deliberately avoided taking the
entire older `RawHelperEquations` parser interface merely to reuse
`scalar_primitives`; only these required imports are supplied. No new trusted
boundary, source restriction or native change is introduced.

The new primitive leaf passed `20261202T181318-1e8cc2b5c846`, with 368 imported
modules / 49,421 audited declarations. Build elapsed 32.821 seconds, audit
4.553 seconds, managed total 52.394 seconds. This validates the leaf; its generic
physical-library and authoritative-source consumers still require rechecking.

Finding 3's span, catalogue-window and watched-replay lemmas passed
`20261202T180907-36ed3a6dd62d` (71,014 declarations). The actual frame-domain
policy and default-frame construction passed `20261202T181523-8fa64a1014d3`
(47,180 declarations). Both used the automatic remaining one worker/thread on
CPU 5. Earlier attempts `180315-61e8de9fe83a`, `180654-e7f0ea396215` and
`180837-3267131f0401` remain failed: they diagnosed a zero-mask cast, local
window/capacity normalization, and deprecated tactic names under warnings as
errors. These were proof-expression repairs, not solver timeout or memory-limit
failures. Single/packed consumer propagation is still pending.

Finding 1 is under implementation. The statement/control and declaration
scanner work has separate Astra Max owners. Native zero-cursor behavior and
failed alternatives are included; initializer calls must retain the reached
parser state and concrete cell storage. No acceptance-congruence success is
claimed yet. The initial two-target attempt `181034-3676a377f425` was interrupted
to reuse an inspected existing generic cache; its completed objects and actual
outcome are retained. Current source-dependent families must still rebuild
where their inputs differ.


### Independent premise review and further narrowing — 18:31 UTC

An [independent Astra Max source review](../review-scalar-primitive-imports-20261202.md)
found one unnecessary requirement in the first primitive repair: the full scalar
source bridge included an independent expression reader and array-attribute
interpretation. The leaf now uses the existing helper-only bridge for its two
lookups and reference reader. The reviewer accepts the corrected source with no
remaining consequential finding in this bounded scope; the corrected leaf and
its consumers still need validation. The earlier leaf success remains attributed
to its earlier inputs.

Finding 3's native frame connection and return-type facts also passed
`20261202T182243-6b406ff8fc94` (76,486 declarations, 490.802 seconds managed,
automatic one worker/thread on CPU 5). These are the raw-domain/Integer consumers;
closed, Single and packed consumers remain pending. Finding 1's statement,
array/text/loop and procedure-row caller batch is running, with declaration
replay implemented separately. No final acceptance or capability success is
claimed.

### Endpoint status clarification — 18:49 UTC

The boundary document now distinguishes the previously delivered
`ApplicationPackageOriginalSourceAssurance` checkpoint from the intended #444
`ScalarExpressionCurrentSourceEndpoints` specialization. The latter still needs
the scanner-composition repair and combined validation; retaining the older
root import does not supply correspondence for the changed callbacks. A stale
sentence saying package proof execution was withheld is corrected to cite its
successful November 30 checkpoint. This addresses the report's endpoint-status
ambiguity without extending any proof claim.

### Native-domain caller checkpoint — 19:08 UTC

The raw and single-file representation repair is integrated at `e088dd1133`
(worker `58706036b5`). Run `20261202T185431-7c0a3be5494c` passed
`ScalarInitializerClosedFunctionWorkers`, `ScalarInitializerClosedProcedureWorkers`,
`ScalarInitializerExpressionWorker` and `ScalarInitializerSingleWorkerBody`,
with 1,356 audited modules and 103,531 declarations. Building took 593.115 seconds
and the fresh audit 12.378 seconds on CPU 5, automatic one worker/thread.
Every captured proof input in that audited closure matches the integrated
version; the seven pending packed consumers and two primitive-source changes
are outside this focused scope. They still require validation. Native mask,
formal-name and watch bounds are derived at these callers; no new Silver
admission restriction is introduced.

Declaration attempts `20261202T184125-6bcd5e2f54ac` and
`20261202T190517-cfb89084b9b6` remain failed. The first built its ordinary
dependencies, then exposed a storage type-name collision and local proof
syntax/bound conversions. The 12-second retry cleared the storage and syntax
issues but found deprecated conditional lemmas and two opaque cursor-bound
definitions. Neither attempt reported a resource-limit failure. The repaired
statement/scanner batch is now running; overall finding 1 remains open.

### Independent caller inspection — 19:14 UTC

The [independent caller review](../review-scalar-worker-callers-20261202.md)
is retained verbatim from the `444_native_domains` subthread, selected
GPT-6.2 Astra / Max. Runtime-confirmed settings, inspection elapsed time and
token/cost totals were not recorded. It inspected the two committed operand/
statement modules and the array, text, loop and single-form drafts at
`52741498b986`, against their Ada callers. It found no semantic discrepancy
within that scope. The generic shell equality includes failed outcomes and
does not assume whole-form acceptance; its concrete worker callbacks and
public endpoint still need to be supplied and checked.

Scanner batch `20261202T190652-70935aadf98e` compiled the text substitutions
and pre-child application guard facts, then failed at 19:13:56 UTC before a
fresh audit. Its loop-header reduction hit the 200,000-heartbeat
Lean elaboration limit; this is distinct from native solver timeout or memory
exhaustion. A controlled-reduction repair is prepared at the same limit, along
with the array/procedure and single-form proof-expression corrections. The
failed run is retained; final acceptance proofs remain unfinished. The static
review supplies no new machine-checked result.

### Declaration operand result and eager-call review — 19:23 UTC

Run `20261202T191416-3a056afa75bc` passed the current-domain
`ScalarWorkerDeclarationOperands` leaf: 97.214 seconds building, 6.252 seconds
for a fresh audit of 960 modules / 77,021 declarations, on CPU 5. It is
integrated at `4d08321a19`, with scanner prerequisite `9edce3e738`.
Captured proof sources in the audited closure match the integrated files.

The independent review's new declaration section confirms the outer-result
equalities and identifies a narrower missing call-site fact. Ada evaluates the
Integer initializer eagerly before rejecting a duplicate or reserved header
name. The proof compared that call only after `head.allowed`, while its rejected
header proof correctly returned the same invalid state independently of the
operand. Derive the actual initializer cursor independently of that guard,
compare the eager call on every attempt, and correct the misleading comment.
The declaration owner is making that repair within #470. The existing leaf
success remains valid for its stated result; the stronger call-site coverage
and enclosing declaration replay remain pending. Boolean declaration source
really does reject its header before invoking the Condition worker.

### Statement returns and form replay — 19:35 UTC

Managed run `20261202T193311-6e92ce718903` passed the array, text, procedure,
loop and single-form replay targets on Linux x86-64: 86.919 seconds building
and a fresh 7.103-second audit of 1,278 modules / 101,170 declarations. It used
the automatic remaining one worker/thread on CPU 5. Worker commit `c4a4526d56`
is integrated at `b81d80add4`, with the scalar-assignment/output prerequisite
at `cab8413b14`. All 1,265 captured proof sources in the audited closure match
delivery; the other 13 audited modules are regenerated certificates.

The preceding `20261202T191649-b6155fad0ab1` remains failed. Its full-return
proofs were repaired through explicit option/conditional congruence and bounded
reduction, without increasing the Lean heartbeat limit. This success includes
the extracted pre-child guard facts and previously compiled operand/assignment
modules. It does not yet connect the concrete declaration and body callbacks
through the whole single/packed scanner. Those callers and final source/endpoint
validation remain required for finding 1.

The separate declaration-consumer run `20261202T192057-cf5405c47aa2` failed
before audit, with array implicit-let, text-context and closed-scan reduction
errors. Its 200,000-heartbeat failure is a Lean reduction-budget result, not
a native solver timeout or memory failure. Eager declaration-call coverage and
these consumers remain under repair; no successful checkpoint is inferred from
their individual compiled dependencies.

### Eager scalar call and scanner consumers — 19:46 UTC

The eager Integer initializer correction is integrated at `3a3919dd7a`
(worker `8991e99d56`). Managed run `20261202T194015-e83eb7c6ae96`
passed the complete operand leaf: 11.790 seconds building and 14.205 seconds
for a fresh 960-module / 77,027-declaration audit. All 958 captured proof
sources in its scope match delivery; two modules are regenerated certificates.
The independent Astra Max reviewer confirmed that it resolves the earlier
all-attempt call-site finding: the actual positive assignment cursor is derived
without the allowed-name guard, and zero/positive cases compare the entire
physical result before projecting the declaration return. The failed
`20261202T193611-69d61c05750c` remains retained as failed.

The scanner consumer batch `20261202T194519-acb3a0cd5753` subsequently
passed BasicStatements, BodyFrame, SingleSelectors and PackedReplay. Its
16.345-second build and fresh 6.948-second audit cover 1,304 modules /
101,924 declarations. All 1,291 captured proof sources match integration
`544ab49ca4` (worker `ab0d6ac368`); the other 13 modules are regenerated
certificates. The earlier `20261202T193724-8b8fd218b946` failed on the
package replay footer equality and remains failed. Both successes used the
shared CPU 5, with the automatic one worker/thread allocation.

These are generic full-result substitutions, not yet a complete physical
acceptance endpoint. Main/local declaration replay and Character/String eager
calls, ranked statement scanners, the concrete public callbacks and package
completion/unit substitution remain required. The lead owns the outer typed
Analyze_Application composition and final endpoint transport; the three Astra
Max subthreads own statement scanners, declaration scanners and package-unit
completion respectively. Existing source and native jobs retain their frozen
inputs and CPU allocations.

### Outer wrapper and declaration replay — 20:22 UTC

Three more focused Linux checkpoints passed on the shared CPU 5 (automatic
one worker/thread). They are still partial validation:

| Run | Scope and integration | Build / fresh audit | Audited scope |
| --- | --- | --- | --- |
| `20261202T201709-dfb0277099c9` | Guarded outer package callback composition; `6cd68d3b5f` (worker `5bce6d62e5`) | 10.915 s / 6.650 s | 1,257 modules, 108,700 declarations |
| `20261202T201805-e8ffec472170` | Seven ordinary scanner variants, closed routine body and application conditional arms; `697f2758f5` (worker `463bd3e9b2`) | 14.772 s / 9.954 s | 1,310 modules, 101,842 declarations |
| `20261202T201857-03f297c2ed3a` | Array, eager Character/String and closed-local declarations; `a808f2fdf2` (worker `ea8c098e6c`) | 10.528 s / 5.821 s | 1,344 modules, 103,463 declarations |

The first two audited closures match all 1,243 and 1,297 captured proof inputs
respectively; their other 14 and 13 modules are regenerated certificates.
The three declaration files match their captured bytes. Its wider closure has
1,330 matching captured inputs, 13 regenerated certificates and one changed
import, `ScalarControlApplicationGuardEntry.lean`, whose independently checked
pre-child guard extraction is already in delivery. The declaration owner is
bringing that import into the next caller audit; exact combined closure parity
is not claimed for this declaration run.

The outer helper was independently inspected by `444_native_domains` (selected
Astra Max; actual runtime settings not exposed). It retains the original source,
charge, specification, Unit, Main and final guards and the full returned records.
The Unit callback equality needs no successful Unit outcome; the Main callback
is substituted only after its actual preceding guards. Concrete worker callback
laws still need to be supplied. This is not a new application-admission premise
or completion of finding 1.

The first outer attempt `20261202T195038-ae2af82ba47a` failed after
1,380.141 seconds of building, mostly rebuilding dependencies from the older
idle delivery cache. Its new target took 2.3 seconds and exposed four local
let/conditional reduction goals. Two zeta-only normalization steps repaired
them, without changed statements or limits. The warm follow-up took 40.634
seconds end to end (33.595 seconds after managed acquisition), including its
fresh audit. All completed dependencies were retained.

The preceding scanner attempts `20261202T194740-a3735abd5e88` and
`20261202T201552-8a5c69e09aa2` remain failed. Declaration attempt
`20261202T201444-9f4dbb34947a` hit the 200,000-heartbeat Lean reduction limit
in the Character cursor helper; its later unknown-constant message was a
consequence of that failed declaration. The successful repair uses the existing
advance theorem with explicit inputs and controlled unfolding, at unchanged
limits. It is distinct from native solver timeout or memory exhaustion.

The application scanner's recursive caller, concrete declaration/public
connections, package-unit completion and final source specialization remain
under implementation or validation. Complete native/Lean assurance, applicable
regression/Rosetta accounting and independent closing review remain required.

### Complete scanner and narrower declaration imports — 20:37 UTC

The application statement/tail scanner and its Main callback constructor passed
`20261202T202851-e58073e2a630`, with an 8.639-second build and fresh
7.125-second audit of 1,308 modules / 101,842 declarations. Worker
`ea99504fa6` is integrated as `ef719e7a9d`. The recursive argument compares
the complete returned record on both positive and rejecting runs. All 1,295
captured proof inputs in its audited closure match delivery; the other 13
modules are regenerated certificates.

Declaration callback construction and full return/expression/output equality
passed `20261202T202931-f425c391a2fd`: 9.486 seconds building, 6.659 seconds
for a fresh 1,348-module / 103,574-declaration audit. Worker `657ea7b722`
is integrated as `65c862db32`. All 1,335 captured proof inputs match delivery;
13 modules are regenerated certificates. This run also checks the current
pre-child guard import, resolving the earlier declaration closure mismatch.

The same audit includes the lightweight declaration catalogue at `610fb11f56`,
integrated as `f0c1cd1cf9`. Its declaration section is extracted unchanged
from `ScalarInitializerPackedReaderDeclarations` into
`ScalarWorkerDeclarationCatalog`, retaining the namespace and original public
facade. The extracted section (the bytes after `@[expose]`, including the final
newline) has SHA-256
`0ff0e91ee94d6c014e12ede2ea79251396191db144b0f91d0c327f22ba2c29e0`.
This removes 702 unrelated imports from this focused path. It is a dependency
reduction, not a changed argument; the original packed facade and its consumers
still require their pending checks.

Both runs used the automatic remaining worker/thread on CPU 5. The full
declaration scanner and concrete single/packed endpoints remain unfinished.
The preceding `202026`, `202146`, `202237`, `202349` and `203034` attempts
remain failed in the retained packet. Their local name, reduction and attribute
diagnostics are not native solver memory failures. The complete native and
source jobs continue on their frozen inputs; no complete delivery is claimed.

### Single Main statement adapter — 20:44 UTC

`20261202T203952-0b5fbb921fab` passed the complete single Main statement
adapter and the representation-aware packed body-family construction. Worker
`5fafa4c06c` is integrated as `d32856359b`. Its 12.243-second build and fresh
9.977-second audit cover 1,315 modules / 101,885 declarations. All 1,302
captured proof sources match delivery; the other 13 modules are regenerated
certificates. The Main statement equality compares the full return after a
positive declaration read, including a rejected body/footer.

Declaration batches `20261202T203122-8272cb8801f5` and
`20261202T204039-0b4fc3223b19` remain failed. The latter compiled the complete
declaration scan and routine-frame lemmas, but declaration-entry and
function/procedure callers still need local elaboration repairs and a successful
audit. The concrete public endpoints remain pending. Native-domain packed
consumers are now checking in an isolated workspace with matching artifacts
from the idle `171250` audit; its final outcome and transfer identity will be
recorded separately. No live proof workspace was used as a cache seed.


### Current-source migration and packed caller evidence — 21:18 UTC

The packed-domain and Main-callback focused checks passed (`204323` and
`211315`), with exact closure comparison to delivery. The
[evidence record](../../evidence/scalar-expression-calls-444-20261130/README.md)
retains their successful audits and the failed intermediate attempts.

The frozen source aggregate failed 18 comparisons in
`PredicateScalarBodyCandidate`: the old assignment signatures and bodies do
not describe the current Function_Catalog/effect-carrying runtime. The response
must migrate the checks to the existing current semantic ASTs, retain the
unchanged target/helper contracts, and connect the same runtime ASTs to the
physical scanner used by the public endpoints. Inspection additionally found
stale ordinary-scanner/Read_Statements expectations and the missing actual-source
witness for Boolean_Target_Component. The source repair is part of #470;
these are not resource-limit failures or deferred hardening.

Independent Astra Max inspection confirmed the current assignment guard/order,
read/write masks, complete runtime/ghost headers and exact ghost spelling. The
runtime AST is authoritative; the ghost bodies are retained as native contract
checks rather than introducing a second independent evaluator. Legacy assignment
precedence/scope lemmas must be identified as model-only, not advertised as the
current runtime tree guards. Current source witnesses pair the selected AST
with the actual worker callback and retain rejection outcomes. The ordinary
loop and application dispatch need explicit rendered/executed bridges. The
ordinary tail's definitional dispatch to its ghost routine is not itself a
proof of Ada's executable return: that link must use its selected, native-proved
Static contract on reached legal frames. These connections remain under repair,
with focused run `211431` started on the unchanged eight-CPU shared allocation.

### Public worker endpoints and executable source trees — 22:29 UTC

The single-file selector/endpoint, packed Main callback and complete package
Unit replay now have successful focused audits. The ordinary tail, ordinary
loop and application statement/tail executable source trees have also passed
separate runtime audits and are integrated. The
[evidence record](../../evidence/scalar-expression-calls-444-20261130/README.md#public-endpoints-and-source-shaped-runtimes--december-2-2229-utc)
identifies their exact inputs, regenerated-certificate scope, visibility-only
closure differences and retained failures. The combined package-wrapper check
and the current authoritative source leaves remain active or queued.

A further independent Astra Max inspection of the final source-facade drafts
found the ordinary-tail equality applied to the same physical worker family,
source frame, full scan, stop and arbitrary saved state as the audited loop.
The source-bound endpoints construct this witness; they do not require program
authors to assert scanner agreement or successful Main execution. This is a
static review of an unfinished integration, not a final acceptance. #470
remains open until the facade and complete source/endpoint checks pass.

### Source migration and complete packed callbacks — 23:15 UTC

The packed outer callbacks/public endpoints and the ordinary tail, loop and
application-statement source checks passed focused audits. The current-source
facade and assignment migration are now integrated, including explicit retained
legacy-model scope. Independent Astra Max inspection found no dropped inventory,
new acceptance premise or dependency cycle. The ordinary-rendering repair also
passed its focused audit after an earlier high-memory attempt was interrupted;
it preserves all three complete equalities using flat tokens and constructor
equations. The [evidence record](../../evidence/scalar-expression-calls-444-20261130/README.md#complete-scanner-leaves-and-packed-endpoints--december-2-2310-utc)
records exact runs, reuse, failures and resource intervention. The authoritative
ordinary/body checks and shape repair are still running; the combined current
source endpoints and complete delivery audit remain required before closure.

### Further assembled review — 23:31 UTC

The [independent follow-up](followup-175e57e90b.md) accepts the primitive-source
repair and the complete worker-backed public, Unit and Main slots that it
inspected. It still finds two missing same-family connections: global package
initializers and default/static declaration-header reads. It also identifies
a remaining raw-context representation excess under `noUserCalls`, distinct
from the already repaired mask/formal/watch fields. A second Astra Max
inspection corroborated the global callback and raw-context cases. No incorrect
admitted program result was demonstrated.

These are accepted remaining #470 repairs, not reasons to narrow admission or
weaken the source claim. Separate Astra Max implementation threads own global
callbacks and native context representation; the lead owns static-header
connections and integration. They will reuse the existing general default-frame
reader theorem, establish reached native arguments and compare full results
including rejection. Productive native/source checks retain their frozen inputs.
New helper contracts must pass focused checks before the final integrated run.
This follow-up is a bounded code review, not completed validation or delivery
approval; the feature remains incomplete and draft.
