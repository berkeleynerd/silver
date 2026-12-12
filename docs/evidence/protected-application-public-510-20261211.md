# Public Application_Basic migration — #510

This is the continuation of the [complete wrapper correspondence](protected-application-wrapper-510-20261211.md).
The owner-authorized protected-object increment remains open. The current work
connects that wrapper to its actual physical statement and packed caller; it
does not claim complete protected-object installation or assurance.

## Full physical wrapper

`ScalarWorkerApplicationBasic` supplies all four callbacks of the current
wrapper. Its getter interprets `Read_User_Call` with `Protected_Getter = True`,
ordinary input policy, the incoming flow and empty array values. Its actuals
use the same physical Integer/condition workers as procedure inputs. The
procedure callback traverses the resolved identity and every native argument
row; the fallback is the existing physical `Basic_Body`. Validity uses the
existing complete body check.

`ProtectedGetterPhysical.input_suffix` proves that all selected getter actuals
are read in the original payload suffix, including rejected selections,
arguments and punctuation. `UserCall.arguments_suffix` supplies the common
ordinary/protected traversal. `Procedure.run_equal` now exports its complete
resolved traversal using explicit public operands.

`application_basic` and `application_basic_from_frame` equate the complete
physical and original wrapper results over the existing native input domain.
They require no disabled protected branch, accepted result or arbitrary
callback equation. The wrapper congruence itself covers every represented
input and callback result, including failure and fallback.

| Evidence | Exact inputs and result |
| --- | --- |
| Focused physical wrapper | `20261211T131625-1f15317fa3ef`, editing `57ae0bfa11`, identical proof/src validator `cb5fe80fb8`; `Silver.ScalarWorkerApplicationBasic`; build 7.768 s, fresh audit 6.308 s; 108,486 declarations. |
| Resources | Native Linux, CPU 6, one managed worker, one Lean thread, 8,192 MiB; host eight-CPU ceiling. |
| Log | `tmp/protected-lean-510/.silver/linux-x86_64/protected-application-physical-60.log`. |

Earlier focused logs 56–59 retain the local projection, role-disjunction,
public-alias and reduction diagnostics. The successful run covers their
repairs. `ScalarInitializerMainStatementTables.statement_prior` now handles
both members of the protected-role disjunction, coordinated with the #509
owner.

## Public caller increment

Implementation `f9f64e9bd1` changes `ApplicationScanReader.statement`, its
recursive `ranked`/`read` route and `StatementSource.physical.basic` to execute
the full wrapper. `WorkerScanner.statementTail` therefore uses it at the actual
packed application endpoint. `statement_basic` proves the selected statement
agrees with the complete original wrapper; `statementTail_application` exposes
the actual recursive caller equation.

The statement interpreter and renderer include rejection of loops in a
protected action and the native acquisition copies on loop entry and exit.
`ScalarControlApplicationFullStatement` is the corresponding full original
statement interpretation. The earlier fallback semantic agreement is retained
under `ApplicationScanReader.Fallback`; it is not asserted of the current
public worker. This is a temporary proof-migration boundary, not a separate
language profile or a compatibility path in the installed scanner.

`Basic.Checked` now requires the full wrapper header and body. The worker
source interpretation pairs that body with the full callback evaluation. It
no longer pairs current source with the old fallback-only equation. The
statement renderer proof is split into a source-independent candidate and a
thin actual-source join, allowing focused checking without another full-file
certificate rebuild.

`ProtectedApplicationBasicBounds` and `ScalarWorkerApplicationBounds` prove
the complete wrapper and statement cursor bounds, including arbitrary worker
results. They use the actual punctuation/terminating-token guards and rejection
branches. `ScalarWorkerApplicationTailSource.tailStatement_at` then discharges
the recursive rank guard at every reached cursor: the guarded callback equals
the actual public statement call. The tail execution proof preserves strict
progress and the upper source bound and retains reads, writes, watched-object,
validity-query and direct-callee fields on rejection. It does not depend on
the removed fallback-only scanner equality.

| Evidence | Exact inputs and result |
| --- | --- |
| Focused public caller | `20261211T133936-76763b7dbe31`, editing `7b1e62993c`, identical proof/src validator `d5b93b9e73`; build 11.520 s, fresh audit 5.202 s; 115,460 declarations in 1,474 modules. |
| Targets | `Silver.ScalarWorkerSource`, `Silver.ScalarWorkerApplicationStatementCandidate`, `Silver.ScalarWorkerMainCalls`, `Silver.ScalarCallPhysicalSource`. |
| Resources | Native Linux, Lean 4.34.1, CPU 6, one managed worker, one Lean thread, 8,192 MiB; host eight-CPU ceiling. |
| Retained outputs | `tmp/protected-lean-510/.silver/linux-x86_64/protected-application-public-66.log` and `protected-application-public-66-evidence.json`. |

This was an incremental focused build with a fresh axiom/module audit, not a
clean build, independent kernel replay or complete project assurance. Matching
successful objects were reused, including the statement candidate from log 63
and cursor helpers from log 64. The retained failed batches 61–65 contain local
proof elaboration/reduction diagnostics and had no successful aggregate audit.
The last stale physical-source callee now uses `binding_collector` and
`bindingRead_canonical` with the full qualification bit. Run 66 covers that
repair and the strengthened reached-cursor rank proof.

## Complete action-scanner specialization

`ScalarWorkerBasicAcquisition` proves that the complete original and physical
fallback retain the enclosing acquisition flag. It covers arbitrary expression
callback results, rejected procedure arguments/guards, failed punctuation,
zero input and unsuccessful progress checks. The proof uses the actual native
body fields and procedure traversal, without an accepted-source premise.

`ProtectedApplicationBasicAction.action_basic_total` consequently specializes
the full original wrapper at the actual action header for both acceptance and
rejection. `ScalarWorkerApplicationAction.action_fallback` carries that same
source-header specialization through the complete recursive public worker.
The header supplies the protected-action role and call policy; conditionals
and tails keep its catalogue, and the actual selector rejects loops. The proof
covers arbitrary physical workers, arbitrary cursors and both acquisition
values. `action_read_equal` then supplies the existing original scanner and
source composition on the unchanged native entry domain. It is not a general
equality for callers whose header can select a protected getter or procedure.

| Evidence | Exact inputs and result |
| --- | --- |
| Complete fallback acquisition | `20261211T135154-fa870a049766`, editing `c1cd6d199f`, validator `169fea692d`; `Silver.ScalarWorkerBasicAcquisition`; 7.036 s build, 4.158 s fresh audit; 79,592 declarations in 978 modules. |
| Complete action scanner | `20261211T135627-999e0cb973cb`, editing `451c38e64c`, identical proof/src validator `241e340536`; `Silver.ProtectedApplicationBasicAction`, `Silver.ScalarWorkerApplicationAction`; 8.236 s build, 5.418 s fresh audit; 108,624 declarations in 1,408 modules. |
| Resources | Both runs used native Linux, Lean 4.34.1, CPU 6, one managed worker/thread and 8,192 MiB. CPU 6 was released after completion. |
| Retained outputs | `protected-basic-acquisition-69.log` / `protected-basic-acquisition-69-evidence.json` and `protected-application-action-72.log` / `protected-application-action-72-evidence.json`, under `tmp/protected-lean-510/.silver/linux-x86_64/`. |

The failed focused attempts 67–68 and 70–71 retain local elaboration,
projection and reconstructed-record diagnostics. The final proofs isolate
assignment field folds before native specialization and reduce exact scope
records after callback substitution. The managed checkpoint records that
diagnosis; none of the repairs changes native behavior or theorem domains.

## Full scanner and accepted-unit typing

`ScalarWorkerApplicationFullScanner` now relates the unrestricted public
worker to `Application.fullScan`, whose basic leaf is the complete protected
wrapper. The proof includes the original recursion guards, conditional arms,
loops and failure results. `ProtectedPackageReaders` supplies the full
reference completion and current package-unit callback. This is native-reader
correspondence; it does not by itself establish semantic safety of every new
protected leaf.

`ProtectedBodyFrameTypes` derives valid native frames and typed metadata from
the actual protected-body entry, component hiding/appending, completion loop
and footer. `ProtectedPackageUnitTypes.read_typed` then joins that trace with
the exact object and routine suffix. Both source-selected body routes retain
an arbitrary incoming state table, including initialized protected cells.
Its callback contracts are explicit; the checked concrete instantiation is
recorded below.

| Evidence | Exact inputs and result |
| --- | --- |
| Unrestricted full scanner | `20261211T145247-3eb0f575a06b`, editing `c6a85d39dd`, proof/src-equivalent validator `b7a07dfd43`; `Silver.ScalarWorkerApplicationFullScanner` and `Silver.ProtectedPackageReaders`; 8.712 s build, 5.818 s fresh audit; 110,257 declarations in 1,494 modules. |
| Full accepted-unit typing | `20261211T150138-25da1fccd902`, editing `deb7cce4c2`, proof/src-equivalent validator `8175016b8a`; `Silver.ProtectedBodyFrameTypes` and `Silver.ProtectedPackageUnitTypes`; 13.238 s build, 7.460 s fresh audit; 91,813 declarations. |
| Resources and retained outputs | Linux x86-64, Lean 4.34.1, CPU 6, one managed worker/thread, 8,192 MiB. Logs and receipts are `protected-full-scanner-87.*` and `protected-unit-types-91.*` under `tmp/protected-lean-510/.silver/linux-x86_64/`. |

The accepted-unit drafts 89–90 failed in local alias reduction before the
successful focus 91. No source or admitted domain changed. These checks reuse
matching objects and freshly audit the focused module closure and transitive
axioms; they are not complete project assurance or an independent replay.

## Concrete completion and package-unit type contracts

`ProtectedApplicationBasicWidths` checks the complete scalar/Boolean/array,
text/output and procedure fallback, then the protected getter and acquiring
procedure branches. `ScalarControlApplicationFullWidths.fullScan_width`
transports all three native table widths through conditionals, every loop
entry/exit, recursive tails and rejected results. The incoming read/write
masks have `maxStates` slots and the direct-callee table has `maxRoutines`
slots. No context, callback-result or successful-scan premise is added.

`ProtectedPackageReaderTypes` discharges the current reference completion's
full `CompletionDomain`. The expression cursor and tables are bounded for
either the original packed source or the selected single-file source. The
ending contract uses the actual semicolon callback on all cursors; it does
not require a bound for unrelated empty fixed-token spellings. Accepted
completion restores the incoming declaration frame with its final bounded
cursor. `PackageReaders.readUnit_typed` then needs only valid text, the
incoming reader-frame and metadata types, and actual unit acceptance. Its
metadata table may contain any initialized private-state prefix.

| Evidence | Exact inputs and result |
| --- | --- |
| Complete concrete contracts | `20261211T152012-f4f027ec2cf5`, implementation `fd5dead003`, proof/src-equivalent validator `83d16e496d`; 13.344 s build, 4.849 s fresh audit; 117,384 declarations in 1,542 modules. |
| Targets | `Silver.ProtectedCompletionMetadata`, `Silver.ProtectedApplicationBasicWidths`, `Silver.ScalarControlApplicationFullWidths`, `Silver.ProtectedPackageReaderTypes`. |
| Retained outputs | `tmp/protected-lean-510/.silver/linux-x86_64/protected-full-widths-100.log` and `protected-full-widths-100-evidence.json`; input digest `db1d453c4e94afc986a533808861f621b27ef4ce1fe98ccc4a2256f2f861cea8`. |
| Resources | Linux x86-64, Lean 4.34.1, CPU 6, one managed worker/thread, 8,192 MiB. The validator was quiescent and CPU 6 released after completion. |

Focus 99 first checked the concrete theorem in
`20261211T151918-082511ec232d` (8.524 s build, 4.991 s audit). Focus 100 checked
the final removal of an unused physical-worker import, which keeps the
reference reader contract independent of that import's seven modules.
Earlier logs 92–98 retain elaboration diagnostics, including dependent
Outcome matching, opaque loop selectors, local aliases and selected-source
rewriting. Successful helper objects were retained. The repair did not
change source, behavior, declared input domains, proof budgets or axioms.
The only foundations in the final fresh audit were `propext`,
`Classical.choice` and `Quot.sound`.

| Round | Settings | Intended and achieved result | Available cost evidence |
| --- | --- | --- | --- |
| Accepted-unit and concrete completion typing | Proof-role policy: Astra Max; actual runtime model/effort not exposed | Full accepted-unit metadata type contract with arbitrary state prefix, followed by concrete callback discharge; checked. Higher-level semantic composition and physical installation remain open. | Runner phase times above; total reasoning/coordination time and token/cost telemetry unavailable. The #509 cache handoff reused checked dependency artifacts and did not rerun their independent source certificate. |
| Ordinary footer dependency | Proof-role policy: Astra Max; actual runtime model/effort not exposed | Complete callee-seeding, dispatch/footer simulation and affected native/unit metadata callers checked; reader bridge may import the separate four-file repair. | Helper and caller phase times below; total reasoning/coordination time and token/cost telemetry unavailable. Matching artifacts retained for the reader's distinct bridge audit. |

## Ordinary completion footer dependency

Implementation `069696a01a` repairs the ordinary completion simulation imported
by `ApplicationPackageUnitMetadata`. The model's complete input already seeded
the frame's direct callees, but the typed dispatch commands omitted the native
assignment. The inspected Ada statement at `silver_output_profile.adb:11182`
is `Input.Scan.Reads.Direct_Callees := Packages.Union_Callees
(Frame.Direct_Callees, Prefix_Callees);`.

The new `setApplicationDirectCallees` primitive represents that nested field
while retaining the rest of the input record. `seedInputCallees_render` checks
the exact assignment tokens with a symbolic prefix;
`seedInputCallees_meaning` checks its complete evaluation for arbitrary prefix
expressions, locals and callbacks. The ordinary dispatcher supplies its
existing empty prefix and carries the native union of frame callees.
`bodyLocals_input` proves equality of the full dispatched input, without
requiring an empty frame mask or a restricted `bodyFor` result. The unchanged dispatcher, return,
footer and body-block contracts then follow over their original domains.

This supporting ordinary interface has no prefix-call callback. The full
current protected completion continues to carry its computed prefix callees
and acquisition flag through its separate checked tree. No `CompletionCalls`,
`InitializationFrame`, ordinary history, completion model equation, rejected
metadata or current protected-completion definition was changed. The source
statement above explains the added assignment; this small renderer check
does not replace the full current-source completion gate.

| Evidence | Exact inputs and result |
| --- | --- |
| Complete helper and footer | `20261211T160632-7c98dee6b640`, implementation `069696a01a`, proof/src/scripts-identical validator `dce7a62835`; `Silver.ApplicationPackageCompletionFooterSimulation`; 62.585 s build, 2.946 s fresh audit; 22,648 declarations. |
| Retained outputs | `tmp/protected-lean-510/.silver/linux-x86_64/protected-footer-callees-105.log` and `protected-footer-callees-105-evidence.json`; input digest `c09393574f054d5346bb7925ade8cdd6ef7643692ac77bee4092b98ee742cc0e`. |
| Caller validation | `20261211T160829-9c491c5f2ac1`, same implementation/validator; 260.033 s build, 4.691 s fresh audit; 112,103 declarations in 1,266 modules. Targets: `Silver.ApplicationPackageCompletionSimulation`, `Silver.ApplicationPackageCompletionNativeImports`, `Silver.ApplicationPackageUnitMetadata`, `Silver.ProtectedCompletionPrefix`. |
| Caller retained outputs | `protected-footer-callers-106.log`, `protected-footer-callers-106-evidence.json` and `protected-footer-callers-106-input-match.json` under the same validator artifact directory. All 2,769 recorded input hashes matched implementation `069696a01a`; input digest is the same as focus 105. |
| Resources | Linux x86-64, Lean 4.34.1, CPU 6, one managed worker/thread, 8,192 MiB; host eight-CPU ceiling and assigned completion repair lane. Terminal collected; CPU 6 released and validator left quiescent for the reader's checked cache transfer. |

The final caller check reused matching dependency objects and freshly audited
the whole focused closure; it is not a clean build, independent replay or
complete project assurance. Its foundations were only `propext`,
`Classical.choice` and `Quot.sound`. The reader received the implementation
commit and exact receipts before its separate shared-bridge check.

Draft logs 101–104 retain the reserved-identifier and renderer-reduction
diagnostics. The successful renderer proof separates the public command
equation from expression reduction, avoiding broad dependent simplification.
No `import all`, proof-limit change, native source change, domain narrowing or
new axiom was introduced. The failed renderer drafts had no successful audit.

The earlier independent run `20261211T143725-730307e0443b` finished with exit 1;
its terminal was collected and CPU 5 released. Its old-input elaboration and
kernel-memory failures, log and productive dependency artifacts are retained;
it supplies no successful assurance result.

## Current-source applicability

A read-only comparison with frozen current-byte validator `2df297f26b` found
identical complete function fragments in `src/silver_output_profile.adb`:

| Function | Bytes | SHA256 |
| --- | ---: | --- |
| Application_Basic | 4,594 | `92662b65e789f10bf182b8a08ab049e0cde8302e75baa1bab051caf66cce0476` |
| Application_Statement | 12,055 | `b2e9514e64d644469d3a2db6d4fcc028339a709421db986abb7289492f03cb57` |
| Application_Tail | 2,048 | `adcb753f6b10f534059502826108a321e4af9595a08f2a2f0cc1a8f6a89e7a82` |
| Call_Function_Head | 1,251 | `40e6cef65deaf6927f802ce0656ef1261c92e23da61049f4adbc46f0fe95c31f` |
| Read_User_Call | 2,693 | `ec2e6b6f98a28ff27b6d1de1001aa71759332ced724b4d117822a462111b9e9e` |

The public physical source requirements now include `GetterHead.Checked`, so
its actual body cannot be omitted when installing the full getter call.
Function-fragment equality does not establish complete current-file assurance.

## Remaining obligations

1. Connect the complete protected getter/acquiring-procedure traces to the
   higher-level execution and automatic-discharge composition. The full
   recursive scanner now has checked native flow, worker equality and table
   widths; the older fallback source-tree account is not a universal semantic
   account for those new leaves.
2. Finish physical/reference equality and source-domain composition for the
   current Main and completion consumers. The current definition modules
   `ScalarWorkerPackageCompletionReader` and `ScalarWorkerPackageUnitReader`
   already select `ProtectedObjects.Completion.run` and the protected unit
   shell. Their downstream proof consumers still need the full current
   implementation installed without any disabled-protected-branch premise.
3. Finish the shared reader admission/domain bridge using its checked current
   specification, initialized state prefix and full unit history (`3e976f7b6d`),
   then propagate the exact metadata and source-context facts through the
   application endpoint. The #509 reader
   owns `ApplicationAdmissionPackageComposition`,
   `ApplicationAdmissionPackageDomains` and
   `ApplicationPackageAdmissionHistory`; its new Current APIs retain an
   arbitrary Main callback for the actual physical Main installation.
4. Reconcile all current-source bindings and complete native/Lean assurance
   and independent review on the final integrated inputs. The frozen
   complete-file wrapper gate `20261211T124058-0cd4fcdfa95b` has passed and its
   terminal was collected. The reader's later actual-source join is
   `20261211T145902-37f3c1629c6f`, committed at `a189880c38`: the retained report
   covers 109,425 declarations and all 2,745 input hashes matched. That join
   reused the verified, quiescent certificate and completed a fresh audit;
   neither it nor the focused reader typing replaces the final project check.

No merge or publication was performed by this subthread. The harness goal is
null. Runtime model/effort and cost telemetry are unavailable; CLI memory was
not updated.


## Concrete protected call execution — 2026-12-11 17:32 UTC

The checked Current admission bridge was imported in `06e2928400` as the
exact 31-file closure identified by the reader. Those files match `7c99aaedf1`;
this preserves the reader's focused result without claiming that the downstream
Main installation is complete.

Implementation `e7f878dfe3` derives the protected getter's source table,
selected body and argument checking from its actual resolver and native input
readers. The occurrence-table helpers now expose the geometry and association
facts shared by ordinary and protected heads. The ordinary source theorem still
derives these facts from its own reader. The protected getter is never coerced
into an ordinary source-head witness.

The concrete procedure counterpart uses the resolved original head, complete
formal traversal and source-declared slot to prove payload checking and
execution on any fitting reached runtime. Its output flow retains explicit
copyback and the native hidden-state resets. The event-extension result retains
the caller's existing input world and effects. The outer acquisition write does
not change these call semantics.

Focused run `20261211T173127-3a99a669caad` passed
`ProtectedApplicationGetterExecution`, `ProtectedApplicationProcedureExecution`
and `ScalarCallWrittenInputChecks`. The incremental build took 5.703 seconds;
the fresh axiom audit took 3.909 seconds and covered 61,011 declarations with
only the standard foundations. All seven changed helper files match the
validator's checked copies. Retained log and receipt are in
`tmp/protected-lean-510/.silver/linux-x86_64/` as
`protected-operation-execution-115.log` and
`protected-operation-execution-115-evidence.json`.

This was Linux x86-64, pinned Lean 4.34.1, one managed worker and one Lean
thread on guest CPU 6, with the 8192 MiB per-process limit. The resource reason
records the host's eight-CPU allocation and assigned Main integration lane.
Earlier attempts 112–114 failed during elaboration of type names and record
projections; their logs are retained. No source, domain, native guard, solver
policy or proof limit was weakened. Proof-role policy selects Astra Max;
independent live model/effort and cost telemetry remain unavailable.

The helpers do not complete recursive Main source composition. In particular,
the ordinary `Statements.StepAt` relation proves acquisition preservation and
cannot be reused as the full protected source relation. The next increment
must retain the actual full-wrapper source witnesses while connecting these
leaves to the recursive block and current worker/outer-admission route. No
complete feature audit or independent delivery acceptance is claimed here.

## Protected statements and full control composition — 2026-12-11 17:57 UTC

Implementation `2fd891dbad` constructs the existing assignment instruction from
the actual protected getter source occurrence, derives its target checks from
the native guards, and proves checking, discharge and execution on an arbitrary
fitting runtime. Its event trace is unchanged and its checked target preserves
immutable scalar cells. The procedure statement certificate retains the resolved
head, complete actual traversal, semicolon and acquisition override. Its checking,
copyback, hidden-state resets and effect extension come from that same native
trace, including when lexical loop frames change local addresses.

The rebinding draft was reviewed and imported in `4af54ede37`; the focused
elaboration repairs and full composition are committed in `b304fa0ddc`.
`ProtectedControlComposition` keeps ordinary `StepAt` and `Walk` unchanged. Its
full relation uses the existing `ControlBlocks.Block`, with explicit source
certificates for the two protected leaves. It checks every branch, discharges
all generated obligations and proves runtime execution and effects for the
selected branch and every loop iteration. The frame helpers cover ordinary
composition, append, lexical scope and global-address agreement. Full scanner
rebinding preserves every returned field on both success and rejection using
declaration agreement alone.

| Evidence | Exact inputs and result |
| --- | --- |
| Protected statement helpers | `20261211T175211-ac22c87606f6`, implementation `2fd891dbad`; `ProtectedGetterAssignment`, `ProtectedApplicationGetterStatement`, `ProtectedApplicationProcedureStatement`; 8.362 s build, 4.516 s fresh audit, 108,548 declarations. All three helper files matched the validator. |
| Full composition and rebinding | `20261211T175639-6a71b24c83ba`, implementation `b304fa0ddc`; `ScalarControlApplicationFullRebinding`, `ProtectedControlCompositionFrames`, `ProtectedApplicationProcedureStatement`; 9.757 s build, 4.668 s fresh audit, 108,682 declarations. All five changed helper files matched the validator. |
| Retained outputs | `protected-call-statements-121.log` / `protected-call-statements-121-evidence.json` and `protected-full-composition-124.log` / `protected-full-composition-124-evidence.json`, under `tmp/protected-lean-510/.silver/linux-x86_64/`. |
| Resources | Native Linux x86-64, Lean 4.34.1, guest CPU 6, one managed worker/thread, 8192 MiB, host eight-CPU ceiling. Matching dependency artifacts were retained. |

The first getter focus rebuilt its affected dependency closure before finding
a local obligation-unfolding error. Drafts 117–120 then exposed missing
impossible value cases and record/monadic projection elaboration; 122–123 found
rebinding record reduction, namespace/linter and obligation-list inference
errors. Their logs are retained. No native guard, theorem domain, source bytes,
proof budget or axiom policy changed. The successful audits use only `propext`,
`Classical.choice` and `Quot.sound`.

These are focused model and helper results, not the complete source-to-Main
composition. A deterministic full-source decoder, its recursive composition
and effects/operand account, the protected semantic package-prefix construction,
and the actual Current Main/outer installation remain to be connected. The
Current reader's structural metadata/history facts do not independently provide
that semantic callable prefix. Complete integrated assurance and independent
review remain outstanding. No publication or merge was performed.

## Recursive full source composition — 2026-12-11 18:10 UTC

`ApplicationBasic.block` now decodes the actual protected-wrapper branch. A
successful protected getter uses its own source-head reader; a resolved acquiring
procedure uses the common native payload traversal, without asserting that the
ordinary `Basic_Body` selector ran. A genuine native fallthrough retains the
ordinary leaf decoder. `full_basic_composition` derives the corresponding full
composition and lexical traits from every accepted original wrapper result.

The full source tree follows `fullScan` and `fullBody`. Its deterministic decoder
preserves conditional arms, counted loops, physical endpoints and source rank.
The full statement/body equations remove recursive rank guards at actual reached
calls on their physical entry domains, preserving complete returned records on
both success and rejection. `full_body_source` then constructs the source tree
and full semantic composition recursively, including every accepted arm and loop
body. Existing `Full.Composition` checking and execution theorems apply to that
same decoded block.

| Evidence | Exact inputs and result |
| --- | --- |
| Source leaves and composition primitives | `20261211T180312-3bb748eca4ed`, implementation `59efee5334`; `ProtectedApplicationBasicComposition` and `ScalarControlApplicationFullSourceReading`; build 8.287 s, fresh audit 4.793 s, 108,736 declarations. All four changed files matched the validator. |
| Recursive full source composition | `20261211T180955-886125a5a882`, implementation `3c70bda2d5`; `ScalarControlApplicationFullSourceBody` and `ScalarControlApplicationFullStatementEquation`; build 14.205 s, fresh audit 4.963 s, 108,793 declarations. All six equation/range/arm/body files matched the validator. |
| Retained outputs | `protected-full-source-leaves-127.log` / `protected-full-source-leaves-127-evidence.json` and `protected-full-source-body-131.log` / `protected-full-source-body-131-evidence.json`, under `tmp/protected-lean-510/.silver/linux-x86_64/`. |
| Resources | Native Linux x86-64, Lean 4.34.1, guest CPU 6, one managed worker/thread, 8192 MiB. All terminals collected; the validator was quiescent after focus 131. |

The source decoder draft was imported as `53930ac601`, and the three full equation
files as `5b98de12ab`. Focused drafts 125–126 and 128–130 retained local projection,
namespace, tactic-layout and let-binder elaboration diagnostics. Matching
successful dependency artifacts were reused. No source bytes, guards, domains,
budgets or axiom policy changed; fresh audits used only the standard foundations.

`FullSourceBlock` intentionally states the semantic and lexical result proved
here. The native read/write/direct-callee mask account and executable operand
correspondence still need their protected-leaf consumers. These focused results
also do not construct the protected semantic callable prefix or install the
current Main/outer-admission route. The reader-owned structural export extension
was requested separately; structural metadata/history is not a substitute for
that callable prefix. Complete integrated validation and independent review
remain pending.

## Full executable operands and mask consumers — 2026-12-11 18:28 UTC

`ProtectedProcedureCallFacts` exposes complete native input-row equality,
source cursor bounds and read/write/direct-callee equations for `CallTrace`,
without an ordinary selector. The getter operand proof retains the root call
and every flattened nested occurrence. `ProtectedExecutableOperands` derives
physical expression sites and runtime text bounds from those actual readings.
`fullApplicationBodySites` and `fullBlockBounds` use the identical decoded block
through the complete source and execution route. The adapter draft was imported
in `64217f977e`; all leaf and adapter repairs are in `84e8f6f2f4`.

The exact protected mask equations retain every field of `ReadEffect`, including
inactive direct-callee bits. Acquiring calls fold all written rows and then mark
the resolved outer identity. `FullMaskTrace` carries these source readings
through native visit order. Commit `250825eea6` adds that trace to
`FullSourceBlock`, including the intermediate masks of both conditional arms
and the actual loop entry/exit boundaries. Commit `7c74debbe1` derives footprint
coverage for full blocks: actual arguments, copybacks, hidden-state effects and
the protected getter target are covered by the native read/write masks. Coverage
is a separate claim from the retained exact mask equations; it does not replace
the direct-callee correspondence.

| Evidence | Exact inputs and result |
| --- | --- |
| Executable leaves/adapters and mask-trace helpers | `20261211T182226-03202a5d3505`, implementation `84e8f6f2f4`; targets `ProtectedControlMaskTrace`, `ScalarExecutableFullBodySource`, `ScalarExecutableFullBlockBounds`; build 10.616 s, fresh audit 5.328 s, 109,864 declarations. Six changed helper/adapter files matched the validator byte-for-byte. |
| Recursive full source masks | `20261211T182348-73b324ee7dd1`, implementation `250825eea6`; target `ScalarControlApplicationFullSourceBody`; build 20.170 s, fresh audit 4.950 s, 108,829 declarations. Three source-composition files matched the validator. |
| Full footprint coverage | `20261211T182744-72bdbab9f7b1`, implementation `7c74debbe1`; target `ProtectedControlFootprint`, including the generalized argument helper and its ordinary callers; build 7.485 s, fresh audit 4.753 s, 108,820 declarations. Both changed files matched the validator. |
| Retained outputs | `protected-full-executable-masks-135.*`, `protected-full-source-masks-136.*`, and `protected-full-footprint-139.*`, under `tmp/protected-lean-510/.silver/linux-x86_64/`; each has a log and evidence JSON. |
| Resources | Native Linux x86-64, Lean 4.34.1, guest CPU 6, one managed worker/thread, 8192 MiB. Incremental dependency artifacts were retained; every successful focus ran a fresh axiom audit. |

Drafts 132–134 and 137–138 retain namespace, dependent-match, record-unfolding,
let-split and projection-normalization diagnostics. The standard 4096 elaboration
recursion ceiling is used for the large native record expressions; solver and
domain limits are unchanged. All successful audits use only `propext`,
`Classical.choice` and `Quot.sound`. Different declaration totals reflect
different imported target closures, not whole-project coverage.

Package-shape/width adapters, the actual protected semantic callable-prefix
construction, and Current Main/worker/outer installation remain pending. The
old ordinary package action constructor uses a different effect context and
ordinary state-spelling invariant; neither is assumed for current protected
completion. A narrowly scoped disabled-catalog scanner equation is being
investigated for action reuse, with no fallback equality for protected-enabled
execution. These remain focused helper results, not complete feature assurance,
independent replay or review. Nothing was published or merged.

## Native workers and package consumers — 2026-12-11 18:40 UTC

`5c88af26c1` derives package operand shapes and read/write/callee mask widths
for `FullMaskTrace`. The ordinary leaf cases reuse their existing contracts;
protected leaves use the original argument traversal and complete mask
equations. `cdcedf8103` strengthens the recursive source construction to build
`FullCheckedSourceTrace` at the same time as `FullSourceBlock`. The public
`full_body_source` contract remains available, while `full_body_source_workers`
and `full_body_workers` expose native worker validity for the identical decoded
block. Source-tree uniqueness supplies the caller's selected block; there is no
separately chosen executable.

| Evidence | Exact inputs and result |
| --- | --- |
| Package shapes and widths | `20261211T183138-fa4fef92c793`, implementation `5c88af26c1`; targets `ProtectedControlMaskWidth` and `ProtectedControlPackageShape`; build 7.614 s, fresh audit 4.960 s, 109,075 declarations. Both files matched the validator. |
| Full native worker/source construction | `20261211T183422-2ed6de61fc14`, implementation `cdcedf8103`; target `ScalarControlApplicationFullBodyWorkers`; build 19.633 s, fresh audit 4.741 s, 108,836 declarations. All five changed helper/source files matched the validator. |
| Retained outputs | `protected-full-shape-width-141.*` and `protected-full-source-workers-142.*`, under `tmp/protected-lean-510/.silver/linux-x86_64/`. |

Both checks used the same native Linux lane, Lean 4.34.1, CPU 6, one managed
worker/thread, 8192 MiB and standard axiom foundations. Draft 140 required the
established record-elaboration recursion ceiling; the source/worker construction
passed its first focused check. These remain incremental focused builds and
fresh audits, not complete assurance or independent replay.

Reader commit `46c4fc659f` was imported as `60ad97ca5f`. Its three proof files
match the reader's successful checkout exactly. The independent reader evidence
is [current-exports/README.md](protected-objects-508-20261211/current-exports/README.md):
run `20261211T183319-cdc4051f741a`, 111,794 declarations, native Linux, CPUs 2–3,
two workers/threads and 16,384 MiB. It derives Values/Tables/Seed from the actual
Current specification reader on its complete domain; it supplies no semantic
callable prefix. Those files have not yet received a combined operation-lane
validation.

The narrowly disabled-catalog scanner and current action-source adapter drafts
are imported in `70db19c993` and `ce4ef32059`; their checking and a full Main-body
helper are in progress. The actual Current Main/outer route and protected
callable-prefix construction remain open. No publication or merge occurred.

## Current action source and full Main construction — 2026-12-11 18:47 UTC

Implementation `26e9d6db3f` checks the disabled-catalog scanner equation and the
actual action-source adapter. Equality to the ordinary action scanner requires
`inAction = true`, which disables protected calls; no protected-enabled fallback
equality is introduced. `ProtectedMainStatements` derives a `FullBlockAt` from
the reached Main declarations and completed semantic tables. Its checked worker
tree, complete source composition, executable sites and execution theorem all
refer to the same decoded block.

Focus 145, run `20261211T184305-e775610f5237`, checked
`ProtectedActionCurrentScan` and `ProtectedMainStatements`: build 8.833 s,
fresh audit 4.894 s, 111,817 declarations and only the standard three foundations.
All three changed files match the frozen validator inputs byte-for-byte. The
retained outputs are `protected-current-action-main-145.log` and `.json` under
the operation validator's `.silver/linux-x86_64/`. This was a native Linux
incremental focused build with Lean 4.34.1, CPU 6, one managed worker/thread and
8192 MiB. Drafts 143–144 retained namespace, Boolean-precedence, acquisition
transport and model-equality elaboration diagnostics.

The helper is not yet the installed Current Main/outer route. During the next
semantic-prefix construction, native protected procedures were found to store
`Completed_Effects` despite disabling the effect context. An invalid caller is
permitted, but a quiet action cannot satisfy a summary that promises a rejection
event. A separate diagnostic theorem and independent source review are checking
the precise defect and correction; no native source has been changed by this
thread. The semantic prefix, integrated assurance and independent review remain
pending.

## Protected-action rejection-summary diagnostic — 2026-12-11 18:56 UTC

`b95a035354` imports `CheckedAction.no_invalid_rejection` from the isolated
design thread (`8ef2496797`). For arbitrary fitting globals and arguments,
`CheckedAction.sound` runs the action in the permitted world `⟨[], false⟩`.
`quiet` makes its event list empty. A true `rejectsInvalid` summary would then
require a rejection event in that empty list, so the theorem proves the bit
false. No caller domain, runtime behavior or guarantee is weakened.

Focus 146, `20261211T184547-ca92a5c899e8`, passed this diagnostic together with
`ProtectedApplicationMainHistory` and `ProtectedMainStatements`. Build time was
204.140 s and fresh audit time 14.722 s, with 124,614 declarations and only the
standard foundations. The imported Current export/history files, diagnostic and
Main helper all matched validator inputs byte-for-byte. Outputs are retained as
`protected-current-history-diagnostic-146.log` and `.json`. Settings were native
Linux, Lean 4.34.1, CPU 6, one managed worker/thread, 8192 MiB, with matching
incremental artifacts retained.

The independent reader reviewed `e6467d3dfb` and unchanged native output source
SHA-256 `770556666d215208685c33c1c422802313084862124bdcc22aa328387b10dba8`.
`Package_Completion_At` disables effects for actions and starts their analysis
with invalid input unreachable, but currently stores `Completed_Effects` for
procedures. A null action therefore stores a true rejection bit. The procedure
signature/call transfer consumes that bit without a caller-validity guard, and
Main trusts it through `Paths.Completed`. `runPackage` passes the caller world
unchanged. This is a blocking source/contract mismatch, not an executed native
regression result.

The review recommends explicitly storing `Procedures.No_Effects` for action
procedures while retaining ordinary `Completed_Effects`; simply omitting the
assignment would preserve arbitrary incoming metadata. The Current completion
model, rendered source tokens, candidate equality and actual-source certificates
must change together. Required checks include complete focused native helper
and affected caller contracts, full-domain action/ordinary summary equations,
direct metadata consumers, the actual source check, and integrated assurance.
The proposed discriminating regression binds `First_Or_Default`, calls a null
protected procedure and ends without `Reject`; the call must not establish
invalid-input rejection. The native correction and regression were not performed
by this thread at this checkpoint.

## Full Current Main and action block — 2026-12-11 19:01 UTC

`1b6d04cf98` derives Current Main declaration selection directly from the actual
specification's export Values/Tables/Seed. `ParsedPackage.mainDomains` supplies
the native frame and metadata facts from the reached history without requiring
Main to accept. `FullSelectedBody` selects one declaration path, block and check
inventory before process arguments are supplied, then executes that same code
for every invocation. The packed Current Main retains the native header, footer
and complete result.

`StatementFrame.fullWorkerScan`, `Declaration.current_packed_read` and
`current_packed_main_invoke` connect the actual declaration and full application
workers to this Main. Agreement covers rejected Main bodies and footers as well
as accepted results. The established ordinary fallback route is not substituted
for protected-enabled execution. These intermediate Main consumers require the
actual completed semantic prefix; deriving that prefix and connecting the
Current outer admission result remain outstanding.

`3ae19c7df1` imports the isolated `ActionBlockAt` constructor from `b428ecbaed`;
`6b88eb82ba` checks its field/namespace repairs. The same actual Completion
context, input and decoded body carry source composition, checked obligations,
silence, disabled procedure calls, loop exclusion, native masks and reader
domains. This helper assumes structural declaration and read-mask agreement,
with no semantic PrefixFacts or callable-safety premise.

| Focused evidence | Exact result |
| --- | --- |
| Main and physical worker connection | `20261211T185451-30e08105f72e`, targets `ProtectedMainWorkerCalls` and `ProtectedMainCurrentFrame`; build 77.791 s, fresh audit 8.421 s, 125,715 declarations. Seven new helper files matched validator inputs. Retained `protected-current-main-workers-149.log` and `.json`. |
| Current action block | `20261211T185928-c73a7240e685`, target `ProtectedActionBlockSource`; build 7.738 s, fresh audit 5.329 s, 110,354 declarations. The repaired file matched the validator. Retained `protected-action-block-source-152.log` and `.json`. |

Both checks used native Linux, Lean 4.34.1, CPU 6, one managed worker/thread,
8192 MiB and only the standard axiom foundations. Drafts 147–148 retained a
missing namespace and an old metadata-guard projection; the latter now uses the
complete current metadata theorem. Drafts 150–151 retained a reserved field
name, shadowing and missing namespace diagnostics. Successful incremental
artifacts were retained. No full assurance or independent replay is claimed.

At 19:00 UTC the lead assigned the native summary correction, regression and
matching model/source certificates to the independent reader on the newer
#509 Ada source. This thread retains Main/action semantics and CPU 6, and has
not changed native source. The exact repair commit and source identity must be
joined before asserting current-source correspondence. The action return
adapter, actual initializer/frame derivation, checked action/library fold and
ordinary suffix remain in progress.

## Current constant initialization and return source — 2026-12-11 19:19 UTC

`547bb05788` imports the isolated current-return helper. `59df1055b7` checks
that helper and constructs a Current specification export inventory instead of
assuming the old `SpecificationInventories` reader. Every ordinary row retains
its original reader/source and initializer obligations; protected dispatches
remain explicit steps of the same current package loop. The accepted source
derives the exact public constant seeds, their validity, defining-byte bounds,
and immutable scalar range rows.

`PackageSeed.Current.source`, `local_state`, `source_execution` and `invocation`
use those seeds to construct the physical routine-entry invariant and execute
the selected local declarations for every fitting private frame and argument
list. They still require the actual routine-frame/source facts and established
earlier-prefix semantics where an initializer may call a routine. They do not
assume a complete accepted ordinary specification or a completed action prefix.

The return adapter keeps the actual disabled Completion operands. Its function
bridge applies only to function kind; procedure results use ordered
`ProcedureResultsAt` directly. It derives return checking, source expressions,
read masks and terminal execution without changing the caller's validity flag.
The procedure's output-row and local-name facts remain prelude obligations.

`c88e4dadfc` proves the public binding prefix from the current loop. After the
protected declaration, any successful continuation is an ordinary routine
signature, so the returned public Integer/Boolean tables are exactly those at
the protected declaration's entry. The source history supplies their order at
that cursor. No global uniqueness-of-spelling claim across private and ordinary
state is introduced.

| Focused evidence | Exact result |
| --- | --- |
| Current seeds, local invocation and return | `20261211T191504-c75bc61ff70e`; targets `ProtectedActionSeedSource` and `ProtectedActionReturnSource`; build 8.959 s, fresh audit 5.196 s, 111,169 declarations. Four changed helper files byte-matched. Input digest `a900792f0a0cb27158c93c06950c8557f1cbfba4093524095c7777ebb9174a07`. Retained `protected-current-seeds-returns-157.log` and `.evidence.json`. |
| Actual public binding prefix | `20261211T191753-f0dfd7e8dbc8`; target `ProtectedSpecificationPublicPrefix`; build 5.641 s, fresh audit 4.390 s, 58,330 declarations. Changed helper byte-matched. Input digest `4f9ca14d8e5a948c58c39eb93700960099be328be6b915b18f9b5ec06d1baa38`. Retained `protected-current-public-prefix-159.log` and `.evidence.json`. |

Both are native Linux Lean 4.34.1 incremental builds using CPU 6, one managed
worker/thread and 8192 MiB. Their fresh audits allow only `propext`,
`Classical.choice` and `Quot.sound`. These are focused results, not whole-project
assurance or independent replay. Failed attempts 153–156 and 158 remain in
their logs. The return-mask recursion issue was diagnosed in the managed record
for `20261211T190946-ab3a1555edbc` and repaired using the same local opacity for
`stateUnion` as the established ordinary return theorem. The seed entry proof
abstracts the complete callback record before case analysis, avoiding reduction
of concrete reader implementations. No limits or proof domains were weakened.

The current action frame helper has been imported at `98d9d393bf` and is being
checked separately. Component source geometry, prelude/frame assembly, the
checked action and callable-prefix fold, ordinary suffix and final Current
outer installation remain outstanding. The independent native summary repair
has been received for review but is not part of these retained input digests.

The frame helper imported in `98d9d393bf` passed after the explicit frame-index
and enumeration repairs in `b9d3d123df`: run
`20261211T192128-0bd323731f03`, target `ProtectedActionFrameSource`, build 9.594 s,
fresh audit 4.616 s, 92,368 declarations, input digest
`e70f1a324a8fd4bf5e0ee11a4a3fcdab84535e7d1c9f1f5f8db6ab07dc9eb337`.
The checked file byte-matched the validator. Evidence remains under
`protected-current-action-frames-162.log` and `.evidence.json`; the same Linux,
Lean, CPU, memory and foundation settings apply. Drafts 160–161 retain only
namespace, indexed-record transport and exact-enumeration diagnostics.

That helper derives the private `StateFrame`, scoped scalar origins and closed
tables from actual member hiding/component installation, transports those facts
through every actual completion row, and derives each positive signature/header
window and local frame. Its remaining `EntrySources` premises concern the public
frame and original component source positions. It does not assume operation
execution or a safe callable prefix.

## Current action runtime and source assembly — 2026-12-11 19:56 UTC

The direct action runtime executes the selected initializer, disabled-effect
block and result without changing the caller's validity flag. Its complete
soundness, silence, write-frame and locality contracts, together with actual
component source positions, passed focused run
`20261211T194733-7c35ca9dbf74` after `c371158e17`. Targets were
`ProtectedActionRoutine` and `ProtectedComponentPositions`: build 6.248 s,
fresh audit 5.246 s, 111,499 declarations. Input digest
`3872875fd3e739ab1c56fc91cfd120155dfc5e955cf4e32d5ae65690097230e4`.
The validator retains `protected-action-runtime-geometry-165.log` and
`.evidence.json`. Native Linux, Lean 4.34.1, CPU 6, one worker/thread and
8192 MiB per process; only `propext`, `Classical.choice` and `Quot.sound`.
This is a focused incremental check with a fresh audit, not complete feature
assurance or independent kernel replay.

The native summary repair and matching model/source prerequisites were imported
at `e6a5e37092` and `1bffe1c838`. The independent reader owns its native and
actual-source receipts. This operation thread changes no further native bytes.

`4df166722b` makes declaration-callback rebinding and original-header cursor
projections explicit. The source helpers now derive private entry facts from
the actual Current specification and body header; the local initializer,
output-prefix, result rows and same-source action assembly remain under focused
validation. `ad48a37954` imports the independently drafted current per-row source
fold; `05912c20dd` imports the current completion/prefix and normalized procedure
slot adapters. Their complete combined audit is still pending.

Failed focused attempts 163–164 and 166–168 remain in their logs. The repeated
entry-cursor reduction timeout was isolated to reducing the entire concrete
callback during `change`: a generic header-position lemma and selective
`unitReaders` simplification remove that reduction, and EntrySources compiled
in 167. Prelude/result helpers also compiled in 167. The remaining source-fold
diagnostics concern explicit mode propagation, declaration projections and
namespace/import resolution; that file is assigned back to its author. The
runtime-summary normalization requires selecting the original footer value
before transporting its unchanged masks. The next focused batch checks that
transport and the full action-library installation contract; no native guard,
input domain, obligation or proof limit was weakened.

The callable action-prefix fold, ordinary suffix, Current Main/outer
installation, complete assurance and independent review remain outstanding.
The live harness goal is null. CLI memory was not updated; runtime model/effort
telemetry is unavailable. No publication or merge is performed by this thread.

## Checked action prefix and schema transport — 2026-12-11 20:18 UTC

`f955d29d09` passed the complete focused action-library/source-row contracts in
run `20261211T195925-96c68d75968a`: build 18.888 s, fresh audit 8.806 s,
120,399 declarations. `530d645993` then constructs the callable prefix from the
actual accepted Current package, starting with the empty prefix and library.
It retains one same-source installation and checked action per operation,
including unused members, and derives component schema validity from the final
native metadata guard. Run `20261211T200502-bd42c4dbdb22` checked
`ProtectedActionCurrentLibrary`: build 21.794 s, fresh audit 5.318 s,
120,421 declarations. Its five recorded helper inputs byte-match the source
and validator. Two source-row/entry changes after the earlier run are covered
by this later imported closure; the older input comparison is historical.

The isolated schema helper imported at `dcd888bb2e` passed run
`20261211T201127-e5edf9211b11`, target `ProtectedCallableSchema`: build 6.168 s,
fresh audit 6.576 s, 74,243 declarations. It retains the exact prefix and
dispatch functions when state rows append, covering every permitted world,
store and input list. Procedure coverage is required for every selected entry,
including identities outside the metadata's completed prefix.

The action history now derives that entry-to-effect-table correspondence.
`ProtectedCallablePrefix` transports all ten callable-prefix fields across
state extension. `ProtectedStateEffects` proves equality of decoded cells for
bounded masks and extracts the protected read/write bounds from the actual
native metadata guard. Their complete focused batch passed run
`20261211T201701-eb67dfc7b48e`: build 7.107 s, fresh audit 5.233 s,
118,832 declarations. Four helper inputs byte-match the source and validator.
Retained receipts are `protected-action-library-171`,
`protected-action-current-library-174`, `protected-callable-schema-175` and
`protected-callable-prefix-179` under the validator's native artifact directory.

These are incremental Linux x86-64 checks with Lean 4.34.1, CPU 6, one managed
worker/thread, 8192 MiB per process, and only `propext`, `Classical.choice` and
`Quot.sound`. They do not establish complete feature assurance or independent
kernel replay. Drafts 172–173 and 176–178 retain missing namespace/projection,
explicit index-bound and Boolean-proposition elaboration diagnostics; no native
source, accepted domain or proof limit changed. The final guard's mask bounds
are being connected through the actual ordinary suffix. Scoped state-name
facts and ordinary routine source adapters, then Current Main/outer installation,
remain outstanding. The existing child owns only the two new ordinary-state
source helpers; this thread owns integration and validation. Selected proof
role is Astra Max; runtime effort/token/cost telemetry is unavailable. The live
goal is null, and CLI memory was not updated.

## Ordinary suffix locality checkpoint — 2026-12-11 20:54 UTC

The current drafts add source-selected ordinary state, expression, output,
full-block and return adapters. Focus 191 compiled the complete output execution,
output invocation, prelude, block-source and terminal helpers, then stopped at
`ProtectedOrdinaryRoutine.localOn`: the full control composition lacked the
`run_agrees` consumer supplied by the ordinary composition. Soundness and write
preservation elaborated; the batch did not reach its fresh axiom audit.

The next focused check adds `ProtectedControlLocality` over every constructor of
the actual full source walk. Protected getters use their checked assignment
execution, and acquiring calls use their source-selected procedure execution;
both retain runtime agreement, source footprints and effect histories. Branches
and loops reuse the existing scalar locality contracts. The check will cover
this complete helper, the ordinary routine and source constructor, and affected
scoped-state callers before any integrated checkpoint. No native guards,
source domains or proof limits change. The child owns only the new ordinary
library installer and runs no proof jobs; the operation thread retains CPU 6.
Selected policy is Astra Max for proof design; live effort telemetry and round
token/cost data are unavailable. Harness goal is null; CLI memory was not updated.

### Checked ordinary source and library — 2026-12-11 20:57 UTC

Focus 194 (`20261211T205542-d1849cbd00b3`) passed the complete new ordinary
source/library helper batch and the affected existing scoped-state consumers:
121,628 declarations, build 10.117 s and fresh standard-axiom audit 6.444 s.
The new full-control locality theorem covers every source-walk constructor,
including getters and acquiring calls within branches and loops. The actual
ordinary block installer retains local/output/return/footer source stages,
full checked initialization and body/return contracts, exact callee and
acquisition metadata, the ordinary procedure effect summary, and the matching
scalar/function and procedure dispatch views. Expression completion retains its
separate source-selected expression route.

Retained validator receipts: `protected-ordinary-library-194.log`,
`.evidence.json` and `.input-comparison.json` under `.silver/linux-x86_64/`.
Input digest `01542499788577d7e538437ed77c9b9b5dd79425cc1e2b81f55861d1cafcf45b`.
This is native Linux Lean 4.34.1, incremental dependency reuse plus a fresh
selected-import audit, CPU 6 / one managed worker-thread / 8192 MiB. Failed
192–193 logs retain the let-bound rewrite and unused-binding diagnostics;
neither affected native semantics or required domains. No complete feature
assurance, independent replay or final Current Main installation is claimed.
The next construction folds all actual suffix routines and discharges their
source-frame premises from Current accepted history.

### Ordinary suffix source diagnostic — 2026-12-11 21:09 UTC

Focus 197 compiled the exact Current ordinary library history; focus 198
compiled all metadata premises, including ordinary scope and prior-function
write restrictions derived from final native metadata. The suffix source helper
still hit the default heartbeat limit while elaborating the concrete protected
body result at its frame consumer. Public callback equality and explicit
completion parameters resolved the other diagnostics. The next focused check
keeps the already-selected readBodyWith result locally opaque, matching the
existing Current admission proof; it does not change computation or raise limits.
The actual initial-library constructor is the existing child's sole new file.
CPU 6 remains the operations validator's reserved lane. No aggregate audit
passed in 197 or 198.

### Checked ordinary history and source frames — 2026-12-11 21:10 UTC

Focus 199 (`20261211T210813-29e2b5953e43`) passed the complete suffix source,
metadata and library-history batch: 121,692 declarations with a fresh audit
using only propext, Classical.choice and Quot.sound. It derives the public frame
from the actual specification, transports it through the protected footer and
ordinary objects, and supplies each actual routine's source frame, signed header,
ordinary scope and retained function-write restrictions. Local opacity of the
selected body reader avoids unnecessary reduction without changing its meaning.
The native Linux Lean 4.34.1 run retained CPU 6, one worker/thread and 8192 MiB.
Six named inputs byte-match the validator; logs, evidence and comparison are
`protected-ordinary-suffix-199.*` under its native artifact directory.
Input digest `92118ece9eb0a9cbfe8950e48636fbca82b40a0fc783de9c2e13929875f8f94b`.
Final initial-library and ordinary-fold construction, Main installation, complete
feature assurance and independent review remain pending. CLI memory not updated.

### Current library, inventories and native Main reading — 2026-12-11 21:34 UTC

Implementation `8b98b1f5f2` now constructs the ordinary suffix from the exact
protected action prefix, retains the complete callable-library history, and
passes that same final prefix and library to Main. `InitialLibrarySource`
keeps the actual protected entry, completion rows, footer and public-frame
restoration. The action and ordinary inventories retain every routine,
including unused routines, its declaration/output/body/return checks, and its
exact predecessor and successor environments. Ordinary expression functions
retain their original expression-body route.

`ProtectedCurrentProgram.native_reading` derives the package history and
`MainReading` from acceptance of the typed native wrapper. No completed semantic
prefix, installed library or Main source witness is an input. Main retains the
entry and scan equalities, the native `Completed` result and argument flag, the
original declarations and full block, and execution for every process argument
list. Its returning Reject/no-output observation on invalid input and its
specified output observations follow from that same reading.

The retained check list includes public specification declarations, protected
actions, ordinary state declarations and routines, and Main. Every listed check
is discharged, with the existing finite checker-step bound. **This list does not
yet include the separate protected-component initializer inventory.** The
specification's raw-value/loader correspondence, including the public frame and
the ordinary state suffix after the protected cells, still requires the #509
composition. The new record's comments identify this boundary; these results do
not establish complete application assurance.

| Focus | Native Linux result |
| --- | --- |
| 205, `20261211T212457-c44eed787796` | Protected/ordinary routine and initial inventories passed: 121,760 declarations in 1,755 project modules; build 12.131 s, fresh audit 5.111 s. All 2,896 captured inputs match the implementation. |
| 209, `20261211T213029-15ca51c1b98d` | Joined native program reading passed: 127,487 declarations in 1,900 project modules; build 11.324 s, fresh audit 5.529 s. All 2,899 captured inputs match. This includes the package inventory and Main reading checked in focus 208. |

Retained logs, evidence and input comparisons are
`protected-current-inventories-205-*` and `protected-current-program-209-*`
under `tmp/protected-lean-510/.silver/linux-x86_64/`. Input digests are
`b17a2f6fa8b3a1edbb6380d357ffa4c917b5e4758e5fbac8b10860779f635f79`
and `3c0690c589902a82532536be84e9a9caf727c74d488486a7f134692ef846984c`.
All checks use pinned Lean 4.34.1, CPU 6, one managed worker/thread and 8192 MiB,
with only propext, Classical.choice and Quot.sound. Dependency caches were
retained; no independent kernel replay or whole-project audit is claimed.

Failures 203–204 were dependent `RoutineCode.result` rewrite diagnostics.
Destructing the complete source record before selecting its terminal result
resolved them without changing the statement. Failures 206–207 were a reserved
field name, a missing namespace and an ambiguous state type. Focus 210 was
rejected before starting a build because two #509 target names are not present
in this checkout; it produced no proof result.

The focused current-source join is running as focus 211, log
`protected-current-source-211.log`. It selects CurrentProgram, the actual
completion, current package-unit and application-wrapper source checks, physical
operand sources and worker sources. The source cache reuse compared the complete
authoritative `src` tree, tool identities, configuration, every selected source
and its import closure against reader run `20261211T191622-b69383258b05`.
Thirty-three matching families and 528 artifact hashes were verified; 188 files
were copied. Four completion families were excluded because their
ApplicationPackageObjectExtent import differs. The recipient builds them on its
own inputs and performs a fresh audit. The cache receipt is
`tmp/protected-coordination-417/510-summary-source-cache-210.json`.

No publication, issue closure or feature merge was performed. The parent owns
#509 initializer/source integration, the combined native and complete Lean
checkpoint, regression reconciliation and independent delivery review. Harness
goal remains null; CLI memory was not updated, and live model/effort or cost
telemetry is unavailable.

A bounded read-only peer check of `8b98b1f5f2` found no issues in the exact
prefix/library linkage, native result and argument-flag retention, or the
action/ordinary/Main inventory concatenation. It confirmed that the #509
component initializer/value boundary is explicit. The reviewer contributed
earlier design work, so this does not count as independent delivery review.

### Source-check memory diagnostic — 2026-12-11 21:54 UTC

Focus 211 (`20261211T213332-9360903832fe`) passed the changed completion
candidate and actual-source binding, package-unit candidate/source check, full
application-wrapper source check, protected-operation source check and several
physical-source adapters. `ScalarOutputReaderSourceChecks` then reached the
configured 8192 MiB kernel memory ceiling in `OutputReadEffects.actual_checked`
at line 23, after 362 seconds. The diagnostic reports memory consumption, not a
failed source equality. The run has no successful aggregate result or audit;
its independent reader-policy check passed, and the remaining group-context
source check is still running.

The managed diagnostic retains that failure and the next focused check. With
about 58 GiB available on this host, retry the complete failed helper at
16384 MiB after the active workspace is released. Keep CPU 6, one worker/thread,
the same source and proof statements, and the existing heartbeat/recursion
limits. Then resume the six-target consumer/source join with the retained
successful objects and a fresh audit. No source-shape pin or domain change is
part of this resource adjustment.

### Source retry scope and Main facades — 2026-12-11 22:14 UTC

The same frozen focus 211 also reached the 8192 MiB kernel ceiling in
`ScalarOutputReaderContractSourceChecks` at line 17 after 555 seconds. The
reader-policy and group-context helpers passed. The function-input source check
is still running; no aggregate success or fresh audit is claimed. All live
threads in the runner, Lake and Lean process tree were observed on CPU 6, and
the host had about 58 GiB available. The existing managed diagnostic now names
both complete failed helpers for the authorized 16384 MiB retry. Their source,
statements, heartbeat and recursion limits will stay unchanged. A further
failure requires a proof-memory reassessment before another combined attempt.

Four Main facade edits are prepared only in the editing worktree. They expose
the checked `current_packed_scan` theorem and forward the public packed scanner,
callback and invocation interfaces to the full Current Main. Their signatures
use structural `Specification.Exports`, which either accepted specification
route can supply, and retain the exact completed package prefix and library.
The comparator is `CurrentMain.calls` / `fullMainScan`. These edits passed a
static signature review and whitespace check but have not compiled. Their
focused validation must wait for the current validator lease to be released.

The shared public application endpoint still requires its separate migration;
these facades do not establish `PackedApplication.analyze`, the public reading
agreement, initializer/load correspondence or complete feature assurance. The
dependency inventory is retained in
`tmp/protected-coordination-417/510-current-public-endpoint-migration-20261211.md`.

At 22:23 UTC, `ScalarCallFunctionInputSourceChecks` also failed after 973 seconds,
with kernel excessive-memory diagnostics at lines 20 and 26 under the same
8192 MiB limit. The run continued with the independent consumer source helper.
The managed diagnostic now expands the focused resource retry to all three
complete failed modules. It still records no source-equality counterexample,
aggregate success or audit for focus 211. All successful objects are retained.

### Checked public Main facades — 2026-12-11 22:34 UTC

Implementation `36bb807984` replaces the old packed Main facade comparisons
with thin forwards to the checked Current workers. The scanner observes
`fullMainScan`; the callback and invocation equalities observe
`CurrentMain.calls`, including rejecting results and protected branches.
Structural export facts replace the old specification-reader equation. The
exact final prefix/library, native declaration frame and full result are retained.

The long-running source focus 211 stayed frozen on CPU 6. A separate validator,
`tmp/protected-main-facade-check-510`, checked the facades on the released CPU 4
with one managed worker/thread and 8192 MiB. Before copying, the prior successful
focus 209's source, generator, tool and complete dependency inputs were compared.
Only 1,896 matching module families were copied; four changed or dependent
families were excluded. All 30,327 copied artifacts were hashed before and after
copying, and no selected family was being compiled by the active source run.
The transfer receipt is `tmp/protected-coordination-417/510-main-facade-cache-212.json`.
The installed pinned native Lean tools were reused read-only at their existing
location; neither the tool installation nor the source validator was moved.

Focus 212 (`20261211T223248-2254e44af808`) passed
`ScalarWorkerPackedPublic` and `ProtectedCurrentProgram`: 127,495 declarations
in 1,903 modules; build 20.605 s and fresh audit 5.593 s. All 2,899 captured
inputs match the implementation. The Linux Lean 4.34.1 audit used only propext,
Classical.choice and Quot.sound. Logs, evidence and the input comparison are
`protected-main-facades-212*` under that validator's native artifact directory.
Input digest: `32b929b0acb37dec9b51ae64bd15b502d3e77b63f4331a0b8f7db4cae9db5a20`.

This is a focused incremental build and fresh audit, with no independent replay
or delivery review. The old public application callback/type migration,
complete initializer/check integration, outstanding source helpers and combined
assurance remain open. No publication or issue closure occurred. Live
model/effort and token/cost telemetry are unavailable; CLI memory was not updated.
