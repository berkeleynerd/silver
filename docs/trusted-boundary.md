# Trusted boundary and verification evidence

The Oracle explicitly places GNAT, GNATprove, Alire, and OS/runtime libraries
outside the requirement to verify Silver-owned implementation code in SPARK.
Lean 4 is additionally approved for machine-checked metatheory. These boundaries
are assumptions about existing external tools and libraries, not permission to
introduce unverified Silver implementation bodies.

The completed [composed-String increment](string-results.md) generalizes output
expressions and adds branch-selected results. Its complete Linux checkpoint
passed with cache reuse and a fresh axiom/coverage audit, without optional
independent kernel replay. The completed [Copy String Values](copy-values.md)
extension passed its full physical Linux native/Lean checkpoint with cache reuse
and a fresh axiom/coverage audit, without optional independent replay. Its
literal-backed constants and fixed-length copies use the existing boundary
described here, without a new runtime operation or trusted dependency. The previous completed
[input-dependent branching](input-branching.md) evidence remains scoped to its
recorded inputs. The [source partition](lean-compartmentalization.md) and
[focused-runner workflow](lean-iteration.md) retain the pinned local tool/cache
trust and complete default audit, with optional separate replay/provenance.

The authorized [shared-bindings revision](shared-bindings.md) uses the same
external dependencies, with explicit range/length obligation channels and
precisely expanded Main advisory handling. Its complete native/Lean checkpoint
has passed. The [common-expression revision](common-expressions.md) retains these dependencies
and adds precisely classified constant-equality advisories. The completed
[sequencing revision](statement-sequencing.md) adds finite statement composition,
precise repeated-output advisories and the larger application report buffer.
The policies below include the completed predicate/path integration. The
[conditional delivery record](branches.md) distinguishes the earlier 5a evidence
from the combined 5a–5c Linux checkpoint and records the native/Lean cache and
test scope. Earlier evidence retains its original input scope.

## Trusted computing base

This table is the consolidated dependency boundary. Verification of calls and
data inside Silver does not verify an external tool's implementation or prove
that a configured pathname selects the intended executable.

| Component | What the assurance argument relies on | Controls and remaining scope |
| --- | --- | --- |
| GNAT 16.1 and its Ada runtime | Ada/SPARK frontend meaning, code generation, ABI, binder/startup behavior, runtime checks, and static-ghost erasure | Alire release origins and recorded binary identities; compiler builds retain `-gnata` and `-gnato`. GNAT and runtime bodies are external. |
| GNATprove 16.1, its translation/Why3 tools, and bundled CVC5, Z3, and Alt-Ergo | Sound flow analysis and solver results, faithful and complete obligation generation, accurate reported evidence, and pinned solver completion for every source schema accepted by Lean's endpoint-discharge checker | Fixed proof options, complete coverage audit, and tool/version hashes. Solver soundness and [bounded-fragment completion](assurance.md#automatic-completion-and-the-external-boundary) are explicit premises; Lean does not prove completion within 100,000 normalized steps and 1,000 MiB per prover process with sufficient environmental resources, and no completeness claim for arbitrary SPARK is made. |
| GPRbuild 26.0 and native build tools | Project interpretation, compilation/link commands, and successful artifacts | Native Alire selection and recorded identities. Assembler, linker, sysroot, and platform development tools remain external. |
| SPARKlib shipped with the selected GNATprove release | Sound ghost-container contracts and GNATprove's mathematical interpretation of unbounded integers and sequences | The report-projection model uses these only as Static ghost observations. The reviewed source-only project selects the pinned installation and keeps build objects under the native host's artifact directory. This is part of the GNATprove trust boundary, not new Silver-owned runtime code or a claim that Silver re-proves the vendor library. |
| Alire 2.1.1 and its release index | Dependency resolution, deployment, environment setup, and integrity of published packages | Pinned Alire archive SHA256 values, checked tool version families and origin hashes, host-specific settings/cache/toolchains. |
| OS, libc, and runtime services | Filesystem and process semantics, private workspace creation, resource allocation, command-line ABI, and exception behavior | Explicit imports and observed I/O contracts below. Stable files, sufficient resources, and functioning services are premises. Ordinary Ada I/O exceptions are not proved impossible. |
| Shell and inherited environment | `/bin/sh` interpretation behind `system` for proof and build tools and the protected work-order absence check, native utility discovery, dynamic loading and SDK selection | For tool commands, setup quotes fixed paths and the driver appends a checked workspace suffix. After an open failure, [`Read_Model`](#library-level-protected-object-boundary) quotes the work-order path with `Shell_Argument` and uses `C_System` to check both absence and lack of a symbolic link. Application arguments use direct runtime spawning. Alire/GPR overrides listed below are removed. Other state, including `PATH`, loader settings and macOS developer/SDK settings, remains trusted. |
| Python setup and generated `Silver_Build`/`Silver_Image_Config` | Correct installation anchoring, byte encoding, shell quoting, external command prefix and original Image support-tool selection | Generated declarations are included in SPARK verification and evidence hashes. Bootstrap and provenance check the private Image overlay and original vendor binding. External-tool selection is reviewed configuration, not a proved property of those tools. Python is not a runtime Silver dispatcher. |
| Python evidence and replay scripts | Honest collection, comparison, and reporting of inputs, tools, diagnostics and artifacts | Tests and content-bound results detect stale/mismatched evidence; detailed Lean provenance is optional. Scripts are trusted for evidence reporting; hashes do not authenticate against an actor who can rewrite both evidence and manifests. |
| Lean 4.34.1 kernel, local object cache and source embedding | Kernel checking, correctly built imported objects, source literals, and Lean's standard logical foundations | Handwritten authoritative bindings, candidate reconstruction checks, source dependencies and fresh actual-import/axiom audit. Separate `leanchecker` replay is optional for investigations and explicit audits. No project-specific axioms or unfinished proofs are permitted. |
| Restricted Ada-to-Lean semantic interpretation | Frontend meaning of the fixed fragment: predefined operators, indexing, evaluation, statement sequencing, branches, loops, returns and machine bounds | Whole-source byte/token/declaration checks constrain the input; GNATprove supplies executable refinement. This is not a verified general Ada parser or complete compiler-semantics theorem. |

The pinned frontend must accept every source line and lexical element fitting
Silver's 4096-byte source bound. Ada RM 2.2 requires support for only 200
characters and leaves the maximum implementation-defined; the vendored GNAT
reference's stated 255-character default does not describe the pinned tool's
observed capacity. Native boundary tests compile 4096-byte single-line programs
and their maximal admitted literals and identifiers. This is a frontend premise,
not a claim of portability to every conforming Ada compiler.

The generated project explicitly names the first and only admitted Main with
`for Body ("Main") use "main.adb" at 1;`. This bypasses GPR2's heuristic source
discovery, whose LF-only comment reader mishandles Silver's admitted CR comment
terminator. Native compilation still reads the byte-identical author source.
The [indexed Main repair](indexed-main-discovery.md) records the relevant source
route, installed observations and exact artifact mapping. No external tool was
modified and no comment form was removed from the language.

The application build command adds `-cargs:Ada -gnatdM` to native compilation,
retaining the project's `-gnat2022`, `-gnata` and `-gnato`. In the pinned GNAT 16.1
frontend this internal,
source-documented option disables current-value replacement: otherwise an inner
contradictory guard can replace a variable by an out-of-range literal while
losing the enclosing path facts, causing rejection of unreachable but valid
Silver assignments. It does not disable static legality checks, runtime checks,
assertions or overflow checking. The generated project and GNATprove options
remain unchanged; the added flag applies only to native compilation of Main
and the selected libraries. The native option is not a claim that GNAT and
GNATprove have identical frontend modes. The
[scalar-guard repair record](scalar-guard-frontend-repair.md) records the pinned
source analysis, controls and validation scope. This configuration belongs to
the existing external frontend premise and must be reconsidered with a toolchain
change; it is not a general public-option guarantee or a proof of GNAT.

GNAT always recognizes bracket wide-character encodings, including under other
character-encoding switches. A literal ending in `[` immediately before a
closing quote and an ASCII identifier character can therefore fail code generation.
Silver explicitly excludes that adjacency in its shared literal rule; whitespace,
comments and punctuation preserve the ordinary ASCII literal. This restriction
keeps the pinned frontend premise consistent with the admitted bytes.

The recorded Linux report-capacity checks used an 8 MiB process stack. `compile`
and `run` reuse a 256 MiB library-level buffer for retained Main and package
audit data. The runtime reports each reuse a separate 262,144-byte local
buffer. The driver's one-based application report slices take the auditor's
direct path without a report-sized stack copy. The
generic non-one-based path retains a rebasing copy in a separate frame; the
driver does not use it. See the [capacity repair](report-capacity.md) and
[fixed-array envelope](fixed-integer-arrays-report-capacity.md) and the
[package envelope](bounded-library-packages-report-capacity.md). The
recursive statement/predicate recognizer consumes stack even for `check`.
The review of `4503d17` measured 3,688 KiB for a 4096-byte source with 1,994
condition parentheses; its deepest compile failed at 5,632 KiB and passed at
6,144 KiB. These measurements include the existing assertions-enabled build;
they do not establish a universal exact minimum. The later
[mutable Integer review](reviews/review-b79b986403.md#optional-improvements)
measured a 143-loop source with the delivered environment records: recognition
failed with `Storage_Error` and exit 1 at a 4,200 KiB stack limit and passed at
4,600 KiB; an independent reviewer measured 4,411 KiB versus 3,196 KiB for a
pre-PR-shaped binary. This exceeds the earlier recognizer observation but
remained below 8 MiB. Fixed-array metadata subsequently added 4,764 bytes to
the copied body context. The [external array review](reviews/review-10cdcd274c.md)
reports loop-frame growth from 29,184 to about 33,950 bytes and recognition of
143 nested loops needing about 5.2–5.3 MiB. Those are reviewer measurements;
the response did not retain a fresh compiler frame-size report.
The [2026-10-28 managed observations](evidence/array-review-response-20261028/README.md#stack-observations)
then admitted, compiled and executed a 4,079-byte/143-level counted-loop program
and a 4,091-byte/159-level constant-array foreach program under an actual
8 MiB process stack. These are input/build-specific observations, not a proved
worst-case bound. The [2026-10-29 subtype observations](evidence/named-integer-subtypes-20261029/stack/README.md)
then admitted, proved, compiled and executed three 4,096-byte sources under an
actual 8 MiB process stack: 141 counted-loop levels, 158 singleton constant-array
foreach levels and 208 conditional levels. They measured native source
`a0d1a69463` with the binary rebuilt at `39d96fa9e5`, before the later ghost
logical-equality annotation repair. They retain their input/build-specific scope;
they do not measure the final subtype binary or establish a universal worst-case bound.
The [2026-10-30 Boolean observations](evidence/boolean-objects-20261030/loop-stack/README.md)
compare parent `fa6b5e982c` with the final Boolean native source. The reported
fixed portion of the dynamic `Loop_Body` frame grows from 31,968 to 35,776 bytes.
Both retained 4,096-byte loop fixtures (141 counted levels and 158 singleton
foreach levels) pass admission, proof-backed compilation and execution at an
actual 8,192 KiB stack. Each report set passes an independent 66-check audit.
These observations do not bound all dynamic stack allocations or establish a
universal stack limit.
The [2026-11-05 interim-repair observations](evidence/interim-review-response-20261105/README.md)
retain admission, proof-backed compilation, source identity, report auditing and
execution of the same 141-level counted and 158-level singleton-foreach fixtures,
plus a 140-level counted loop with a nonstatic slice at the deepest body. All
three 4,096-byte sources pass at an actual 8,192 KiB stack on native snapshot
`5c84335cb5`; the third exercises the added token-context scanner. These are
input-specific observations, not a universal stack bound or a new frame-size
measurement.
The [2026-11-15 Linux ARM64 observations](evidence/scalar-procedures-20261115/regression-recovery/arm64-stack/README.md)
measure the November 15 assertions-enabled compiler on three exact 4,096-byte
sources with 2,001, 1,993 and 1,765 nested condition parentheses. All fail with
`Storage_Error` at an 8,192 KiB stack; the first two also fail at 12,288 KiB;
all pass at 16,384 KiB. Their 4,097-byte companions remain rejected as outside
the source limit. Object-code inspection and direct debugger stack-pointer
measurements identify 6,416 bytes per nested group along this route. These
measurements establish the cause and a sufficient setting for these cases
on that build. The Linux ARM64 setup instructions used 16 MiB at that checkpoint.

The [2026-11-21 named-array observations](evidence/named-array-parameters-410-20261121/stack/README.md)
measure the new Linux x86_64 metadata layout: `Body_Context` grows from 38,900
to 64,264 bytes, and each nested loop copies that context. Three 4,096-byte
counted/foreach/Range inputs fail admission with `Storage_Error` at 8 MiB and
pass at 16 MiB. These reviewer observations are admission-only; the linked
record tracks the separate managed full-route follow-up and the November 22
external review's callable-body measurements. Counted loops in a function and
procedure need 13,436 and 13,564 KiB respectively in that review's 64 KiB-resolution
admission measurements; a formal-array Range nest needs 12,349 KiB. All fit the
16 MiB setting on that build. The named-array layout and callable measurements
are specific to x86_64.

On December 13, Linux x86_64 measurements found that a 4,096-byte protected
action with 211 nested conditionals and its truncated counterpart with
360 unclosed conditionals each exhausted a 16 MiB stack. The existing
named-array regression's counted-loop procedure also exhausted 16 MiB when
the compiler reread its source after admission. Before the Boolean reader
repair, deeply grouped static Boolean expressions exhausted 64 MiB. The
non-inlined Boolean atom helper builds the large parser context outside the
recursive primary reader. Focused controls at 64 MiB exercised these routes
on the repaired compiler, including normal rejection of malformed inputs.
The setup guidance uses `ulimit -S -s 65536` on Linux. The December
measurements cover specific x86_64 inputs and builds. A universal stack bound
remains unproved. [December stack evidence](evidence/protected-objects-508-20261211/stack/README.md)

Per-level environment-copy redesign remains deferred with #119.
The external
[sequencing review](reviews/review-9b99d52.md) observed `Storage_Error` and exit
status 1 with a 2 MiB stack before the report-storage repair. Such resource exceptions are
not currently mapped to the driver's normal infrastructure-error status 3.
Sufficient stack and memory are environmental premises; these observations do
not change language membership or establish automatic proof completion.

## Interval-checked Integer division boundary

The [division extension](integer-division.md) retains the existing tool pins,
source and operator budgets, runtime libraries and external solver premises.
Its [semantic/discharge chain](assurance.md#interval-checked-integer-division)
uses truncation toward zero for `/`, divisor-sign `mod` and dividend-sign `rem`.
The restricted Ada interpretation must assign those meanings to the actual
native helper expressions and frontend-generated application operations.
Minimum/-1 quotient overflow remains excluded; remainder by -1 is defined even
at minimum Integer. Zero-before-empty rejection is an explicit conservative
membership restriction, corroborated by successful vacuous frontend probes.

Faithful and complete pinned-tool obligation generation includes
`VC_DIVISION_CHECK` with the nonzero-divisor meaning, applicable static
elimination and the existing overflow channel. Every emitted record must still
be proved with complete selected-unit coverage and the checked provenance.
Accepting that spelling does not establish semantic validity or external solver
completion. The [feature-local envelope review](integer-division-report-capacity.md)
extends the retained Main bound to 15,421,440 bytes under the inherited producer
and frontend correspondence assumptions; that increment retained 16,777,216-byte storage.
This source-derived calculation introduces no binary-attestation claim and does
not resume deferred whole-language capacity work. The
[capability record](integer-division.md) retains the completed native,
source/Lean, sample and review checkpoint.

## Fixed-size Integer array boundary

The [array increment](fixed-integer-arrays.md) retains the pinned frontend,
SPARK/Why3/solver and Integer-meaning premises. Anonymous one-dimensional arrays
are explicitly initialized component by component. Static bounds and aggregate
cardinality establish their shape; nonempty contained subscript intervals
establish index safety. Constant and mutable body reads use their declared
component range, which is full Integer for `of Integer`. Source correspondence and the complete capability checkpoint are tracked
in the capability record; example runs alone do not establish the guarantee.

The [producer account](fixed-integer-arrays-report-capacity.md) identifies
`VC_INDEX_CHECK`, aggregate conversions and the exact Main
`array-initialization` advisory. Failed heuristic recognition withholds a flow
initialization fact; it does not assume initialization or omit obligations.
The exact rule/message pair and metadata are classified separately from proved
checks, with the Python audit also checking the exact SARIF diagnostic multiset.
Main's 32 MiB retained report storage covers the 25,084,928-byte producer envelope,
including repeated nested-loop notes. Runtime/null report limits and the
language's source/operator budgets remain unchanged.

The [constant-iteration extension](constant-array-iteration.md) retains these
premises. Ada's element denotes the actual component of the selected constant
array; it does not snapshot the array. The semantic proof establishes component
preservation through nested bodies and separation from scoped scalar identities.
The [producer account](constant-array-iteration-report-capacity.md) inspects
GNAT's hidden index loop and component renaming. Its 31,269,376-byte envelope
includes implicit index accesses and the shorter source syntax within the same
32 MiB allocation. The extension's
[complete Linux checkpoint](constant-array-iteration.md#delivery-assurance-and-validation)
records native obligation coverage, authoritative source correspondence and the
whole-project Lean/module/axiom audit. Producer probes corroborate the inspected
routes; they do not replace those arguments. The existing frontend, tool, local
cache and environmental premises remain unchanged.

The [named Integer subtype extension](named-integer-subtypes.md) uses the same
pinned frontend and scalar range-check routes. Static subtype declarations and
optional narrower static object constraints must fit their direct Integer or
named subtype parent. Component bounds constrain initialization, indexed writes,
body reads and constant-array loop elements; they do not change Integer's
arithmetic meaning. The [producer account](named-integer-subtypes-report-capacity.md)
rechecks the static subtype routes and shorter scalar declarations, yielding a
31,822,336-byte Main envelope in the same 32 MiB allocation. No diagnostic class,
trusted runtime import or source budget is added. The
[complete Linux checkpoint](named-integer-subtypes.md#delivery-assurance-and-validation)
records native obligation coverage, authoritative-source correspondence and the
whole-project Lean/module/axiom audit for the implemented feature in
[PR #289](https://github.com/berkeleynerd/silver/pull/289), merged on 2026-10-31. Earlier stack observations retain their exact measured inputs.

## Boolean scalar boundary

The [Boolean extension](boolean-objects.md#delivery-assurance-and-validation) retains the pinned Ada,
SPARK, Why3 and solver premises, the existing runtime imports and report policy.
Boolean values use predefined Standard.Boolean meaning. Eager logical operators
evaluate both operands; short-circuit operators preserve Ada's conditional
evaluation. Stored flags do not assert relations to other values or to external
input validity.

The [producer review](evidence/boolean-objects-20261030/producer-review.md)
identifies Boolean logical, comparison, conversion and flow-advisory routes.
They use existing operand obligations and introduce no new root safety class.
The xor producer expands each operand twice, so the language excludes an xor
inside either operand of another xor. This is a restriction for the pinned
toolchain's formula capacity, not an Ada requirement. Independent xor operations
and ordinary Boolean temporaries remain admitted. The existing source and
arithmetic budgets and 32 MiB report allocation are unchanged. The linked
delivery checkpoint records complete Linux native and Lean/actual-source assurance on
`8f676fc40975781cdcaa50772d4d95f7e40054a1`, including
the reviewed ghost equality repairs and regression applicability. The repairs add
no trusted assumption or unchecked obligation path.

## Fixed-size Boolean-array boundary

The [Boolean-array increment](boolean-arrays.md) retains the pinned Ada/SPARK,
frontend, Why3/solver, runtime-import and report-policy premises. Components use
predefined Boolean meaning. Static nonempty bounds, exact explicit aggregate
cardinality and nonempty contained Integer index intervals establish the same
shape and index requirements as the existing fixed-array fragment. Stored flags
supply no predicate relations. No new trusted operation or assumption is added.

The [capacity review](boolean-arrays-report-capacity.md) recorded in the
capability record retains the 31,822,336-byte Main envelope within the existing
32 MiB allocation, separating Boolean comparison routes from Integer
component-conversion reservations.
Its four native producer probes passed on 2026-11-06: aggregate reads/writes
`20261106T200711-a8699a3bdebd`, comparison/xor
`20261106T200723-cd4c48c06a5f`, Character/String initializers
`20261106T200733-8dbd9314fda8`, and guarded indexing
`20261106T200744-47eca4474ae3`. These corroborate the selected producer routes;
the source-derived capacity and complete discharge arguments remain required.

The earlier Boolean-array Linux x86_64 layout observations compare baseline
`430d20668407a621945456743818172d02c8db6c` with source
`d82f6880924196f6fccc2077ed86b71c6a31683d72b8e2a935d494b7d62296f4`
and compiler
`1cf857171f9af64e20bfdb2fb2a32e411ceefc67a26168acf5e1fa83961d0796`.
`Body_Context` grew from 38,216 to 38,896 bytes (+680); the `.su` dynamic
`Loop_Body` entry's printed fixed portion grew from 38,496 to 39,168 bytes
(+672). The latter is not a total dynamic-stack measurement. Managed run
`20261106T223744-e0c6eddfa117` passed check, compile and execution for three
4,096-byte fixtures at an 8,192 KiB stack limit: `counted` (141 nested loops),
`foreach-singleton` (158 nested Integer-array element loops), and
`counted-slice` (140 nested loops with a String slice).

These dated observations retain their exact earlier source/build scope; they
do not measure the final compiler or establish a universal 8 MiB stack bound.
Sufficient stack and memory remain environmental premises. Linux native
proof/build and complete Lean/source checking passed with the existing trusted
boundary. The [delivery record](boolean-arrays.md#delivery-assurance-and-validation--2026-11-07)
keeps those results, final runtime applicability and closing review status
distinct. Earlier dated frame and stack observations retain their original
input/build scope; no new trusted premise is added.

## Small scalar-function boundary

The [scalar-function increment](scalar-functions.md) keeps the same Ada/SPARK,
GNATprove and Lean pins, runtime imports and source/operator limits. Its
[delivery record](scalar-functions.md#delivery-assurance-and-validation) retains
the complete native and Lean/source checkpoints and final review status.
Function-bearing applications use
the pinned producer's `--no-inlining` mode on the unchanged author source;
each declared function is checked over its complete formal domain. The exact
source-derived entity inventory, safety records, termination witnesses and
local dependency policy are described in the
[assurance argument](assurance.md#small-nonrecursive-scalar-functions).

`--no-inlining` does not hide the defining equations of visible Ada expression
functions. The [November 30 #464 producer account](reviews/review-expression-function-completion-boundary-20261130.md)
records the original-expression return route, visible defining axioms and call
post equalities, and the standard/refined package visibility distinction.
Silver admission still uses complete declared result domains. Its Lean model
does not model every Why hypothesis or prove a solver-search bound. The existing
pinned-generation and portfolio-completion assumptions apply to each actual
source occurrence and required check under the shipped limits. The
[delivery checkpoint](scalar-expression-calls.md#delivery-assurance-and-validation)
covers the original-source producer checks and the subsequent sequential-output
repair under these tool assumptions.
The earlier matched exploratory expression/ordinary-body commands took 547.376/15.830
seconds; one CVC5 attempt exhausted its allowance after 501.561 seconds before
Z3 succeeded. These observations establish a possible search-cost increase,
not a universal timing bound or a complete-capability validation result.

The [producer/capacity account](scalar-functions-report-capacity.md) originally
bounded the Main/local-function report at 33,149,440 bytes within its then-selected
33,554,432-byte allocation. The #391 formal-advisory allowance is now covered
by the combined procedure account's 49,279,744-byte envelope. Its then-selected
64 MiB allocation has been raised to 256 MiB by the
[package capacity account](bounded-library-packages-report-capacity.md).
The original source-byte charges and pinned-producer
serialization premises received a
[bounded independent review](reviews/review-scalar-function-capacity-20261107.md).
The added metadata allowances are a storage argument, not a proof-time or
peak-memory bound. The formal/signature pool remains source-derived; no new
independent author-visible count limit is introduced. Earlier stack observations
retain their recorded compiler scope. Sufficient stack and memory remain the
existing environmental premises.

## Small scalar-procedure boundary

The [procedure increment](scalar-procedures.md) retains the function
increment's tool pins, unchanged-author-source and `--no-inlining` premises.
Every declared procedure is analyzed, including unused ones. Its exact
source-derived inventory identifies each formal's exact name and mode for the
two formal-dependence advisories, and `out` formal names for the successful
initialization records. Function termination witnesses remain
required; this producer emits no procedure termination witness. Procedure
termination must instead follow from the constructive earlier-call and finite
body semantics, as specified in the capability record.

The [procedure capacity account](scalar-procedures-report-capacity.md) extends
the retained Main envelope to 49,279,744 bytes, originally using a 67,108,864-byte
allocation and matching shared file-reader bound. The package extension raises
both allocations to 268,435,456 bytes. Runtime/null report domains remain
262,144 bytes. This is a local storage adjustment under the existing producer
premises, without a new general capacity, stack or proof-time claim. The
[delivery record](scalar-procedures.md#delivery-assurance-and-validation) links
the reviewed implementation, complete native and actual-source/Lean checkpoints,
applicable regression coverage and the measured Linux ARM64 stack environment.
Earlier dated stack observations retain their original build/platform scope;
sufficient stack and memory remain the existing environmental premises.

## Named scalar argument boundary

[Named scalar associations](named-scalar-arguments.md) add no external tool or
runtime dependency. The original source, including selector spelling and written
argument order, is sent unchanged to GNATprove and GNAT. The inherited Ada/SPARK
frontend premise includes binding each association to the declared formal;
Silver's source-to-formal permutation argument independently preserves its own
admission model and payload checks. All input payloads use the incoming state,
and conservative alias restrictions make writable copy-back independent of order.
No specific argument evaluation order is promised.

The [producer inspection](evidence/named-scalar-arguments-392-20261117/producer/README.md)
records the selected call iterator and the existing conversion/flow routes.
Named selectors do not add payload evaluations or copy-back vertices. The
[capacity derivation](scalar-procedures-report-capacity.md#named-scalar-associations--392)
retained that delivery's envelope and 64 MiB allocation under the same producer
premises. Diagnostic policy is unchanged. Complete #392 native and
Lean/actual-source checkpoints passed, including the whole-project module/axiom
audit. The [capability record](named-scalar-arguments.md#delivery-assurance-and-validation)
links their exact evidence, passed complete suite and independent closing
review. These results preserve the frontend and environmental
premises above.

## Scalar guard refinement boundary

The [guard delivery](scalar-guard-refinement.md#delivery-assurance-and-validation)
retains the same tool pins, runtime libraries, source/operator budgets and
external premises. Its [assurance chain](assurance.md#scalar-guard-refinement)
connects current read intervals to declared assignment bounds, bare resolved
mutable/index comparisons against Ada-static thresholds, assignment replacement,
branch hulls and captured loop bounds with mutable widening. Immutable snapshots
retain their values and staticness; contradictory scalar outcomes retain the
incoming interval and do not waive static legality or prune String/input facts.
No expression inversion, variable relation or loop-carried scalar invariant is
assumed.

Native verification establishes the checked contracts on their explicit domains;
the source bridge retains the Ada/frontend interpretation and executable-wrapper
premises. The final whole-project source/module/axiom checkpoint and independent
reviews are recorded separately from exploratory sample and frame observations.
The [compiler advisory assessment](reviews/review-scalar-guard-array-initialization-advisory-20261026.md)
classifies only the pinned compiler's exact array-initialization information-loss
advisory under strict JSON/SARIF metadata and existing source/provenance policy.
It withholds an initialization fact without suppressing a safety check. The
narrow malformed-message guard preserves the classifier's acceptance rules.
That guard delivery left application policies unchanged; the fixed-array
extension above separately reviews the same advisory in Main.
The [feature-local frame account](evidence/scalar-guard-refinement/parser-frame-account-20261026.md)
retains qualified applicability of the observed parser build to the final
Static-only delta under the existing ghost-erasure premise. Those observations
and conditional payload calculations establish no universal 8 MiB stack bound,
malformed-prefix capacity theorem or all-route primary-stack bound. Sufficient
stack and memory remain environmental premises; deferred capacity work stays
deferred.

## Static task boundary

The [persistent fragment](static-tasks.md) selects the same compiler-owned
Ravenscar restrictions, policies and sequential partition elaboration as the
[finite protected form](#library-level-protected-object-boundary). The
tool inputs and the environment and workspace assumptions below apply to
both. The task form relies on the runtime to complete elaboration before
activation, create the declared workers, preserve their lifetimes when
Main returns, provide adequate stacks, and implement the default-priority
and protected exclusion rules. On the observed Linux configuration,
priority 48 and the conservative ceiling comparison 97 ≤ 97 are separate
from the OS scheduling policy. The [experiments](evidence/static-tasks-547-20261215/README.md)
ran unprivileged. There is no assumption of fairness, bounded waiting or
real-time scheduling success.

The [entry form](protected-entries.md) further relies on Ada barrier
evaluation under exclusion, storage for one pending call, suspension
without holding the object, service of an opened queued call before
unlocking and completion on behalf of the original caller. The thread
that services the call can differ from that caller. The scheduler can
delay the caller's resumption. The producer must implement SPARK's flow rules
for blocking and distinct callers, including implicit and indirect paths.
The compiler also restricts the source call graph and checks the paired
ALI records. The producer's queue metadata operand is not a measurement
of available runtime storage.

On the [qualified Linux x86-64 build](evidence/protected-entries-570-20261216/repair584/README.md),
GNAT 16.1 uses its general protected-entry routines. An already completed
call can return after an atomic state check. Otherwise the caller checks
completion under its task lock after every wake. An early wake sends the caller
back to the wait loop if the call is still pending. Service executes the action under the object lock,
publishes completion and can signal the caller before releasing that lock.
The next acquisition must succeed before the caller can reuse its record.
This order permits an indefinite wait with no second submission.

The environment task has a different wait. Activation loops on a count,
but the restricted master waits once after Main. Its continued suspension
relies on the [pinned glibc 2.41 condition-variable behavior](evidence/protected-entries-570-20261216/repair584/runtime-review.md),
a fresh environment condition, working mutex and futex operations and
the absence of cancellation, unrelated notifications or interposition.
The last activation acknowledgement supplies the only possible signal.
A signal consumed during activation cannot release the later master wait.
This qualification is specific to the linked runtime and libc. Recheck
it when either changes. The worker test does not exercise an early return
from the master wait.

### Clock and absolute waits

The [periodic worker](periodic-workers.md) additionally relies on the
pinned GNAT 16.1 Linux x86-64 implementation of `Ada.Real_Time`, including
its non-SPARK body, and the matching GNATprove time model. Assume successful
elaboration, task activation, clock resolution and clock reads. Linux
must provide normalized, nonnegative, nondecreasing `CLOCK_MONOTONIC`
values representable as signed 64-bit integer nanoseconds. The worker's
condition variable and the absolute wait use this same time base.
Initialization, lock, unlock, relock, yield and timeout services must work.
There must be no premature timeout, abort, cancellation or interposition.
The separate environment wait assumptions above still apply.

The [runtime qualification](evidence/periodic-workers-586-20261217/README.md)
depends on the selected binary's unchecked addition of its 183-day
lookahead, signed minimum and past-target comparison. If the internal
sample is too late for the addition to fit, every admitted request is
already due. This argument depends on that instruction sequence. A
change in runtime, representation, clock selection, libc or compiler
options requires reassessment. Clock failure can give an unusable value.
A failed service may block indefinitely, wake early, raise an exception
or terminate a worker or partition. GNAT need not report each failure to
the application. None establishes a successful requested wait or release.
The language admits no recovery code or timing promise.

### Periodic mailbox

The [combined form](../language.md#periodic-worker-and-absolute-delay)
uses both the entry and clock assumptions above. The
[Linux probes](evidence/integrated-mailbox-602-20261218/runtime.md)
checked both declaration orders. Sequential elaboration places the
initialized object before activation. It does not order the first
consumer call against the producer's clock sample. The producer waits
on its own condition outside the object. The consumer can already be
queued. Neither worker's wait or completion supplies a notification
to the environment after activation.

After expiration the producer may still wait for the lock. If the
procedure opens the barrier for a queued caller, the runtime must
use the updated state, run the entry under the same acquisition and
publish completion for the consumer. Its wake can precede unlock.
The [execution model](../proof/Silver/PeriodicMailbox.lean) groups
service and release into one step. This relies on exclusion through
the final rescan and unlock, including before the consumer can reuse
its call record. The producer cannot arm a new delay during service.
Both [worker stacks](evidence/integrated-mailbox-602-20261218/capacity.md#execution-storage)
must accommodate the entry body.

Exhaustion ends producer calls. An open barrier can still admit the
consumer. A queued consumer can remain suspended forever. The
[sample](../samples/periodic_mailbox/) can coalesce signals while one
is pending. A completed wait establishes neither dispatch by a deadline
nor receipt of a value. The application has no output or failure
reporting channel. Process survival alone cannot establish service.

### Scalar worker boundary

The [scalar worker](scalar-workers.md) relies on the same configuration,
activation and lock semantics. The [runtime qualification](scalar-worker-runtime.md)
also requires a live caller-owned result slot, a valid descriptor for
the entire outstanding entry call and visibility of the completed
write before the caller copies it back. The worker can wake before
the thread servicing the queue unlocks. Its private calculation
requires no access to the object. Publication must acquire it anew.
The Linux observations and selected frame sizes depend on the stated
ABI and runtime. Every admitted body needs sufficient storage on
both potential service stacks.

The [contract](../proof/Silver/ScalarWorkerPipeline.lean) requires
faithful check generation, sound elimination, completion for the
bounded work, correct initial states and preservation of individual
steps. The correspondence is over abstract control states. Unwritten
locals have arbitrary ghost contents. A read requires an actual write.
The projection groups internal instructions, wake retries and lock
operations. It describes the response to a supplied schedule, without
requiring Linux to realize every schedule. The modeled protected
ceiling of 97 and default priority of 48 describe Ada semantics.
They imply no Linux scheduler priority change.

The [producer](../proof/Silver/ScalarWorkerDelivery.lean)
supplies each generated obligation together with its original
occurrence and location. The audit compares the multiset of generated
obligations with the proof job and the multiset of locations with SPARK
and SARIF. Both comparisons preserve multiplicity. Swapping locations
between two formulas would preserve both multisets. The exact pairing
depends on faithful translation.

The [report comparison](../proof/Silver/ScalarWorkerPublication.lean)
starts with readable reports within capacity, successful common JSON
checks and the producer's decoded rows for that same proof invocation.
It assumes the specified status, locations and messages of warnings,
worker checks and arithmetic records. The [scalar reader](../proof/Silver/ScalarWorkerPolicyRecords.lean)
checks their owners, witnesses and claim dependencies. The separate
[ALI scan](../proof/Silver/ScalarWorkerPolicyPrinted.lean) derives the
graph verdict from the physical header and graph rows in both phases.
JSON, message and coordinate decoding, tool and runtime integrity,
private stable files and accurate production of the original unit
dependencies remain essential. Agreement of a specification checksum
and release across units and equality of corresponding ALI phase bytes
cannot authenticate a body. The graph readers select the call,
locking, queue and globals records. They do not reconstruct scope
parentage from every `EK_FLOW_SCOPE` row.

The independent Why audit checks the selected work orders, check
labels, caller identities, ordered calls, private operands and
assignment target. It relies on the translation of the receiver,
control flow and formula at each label. Neither that comparison nor
agreement with SARIF proves the external translator or solvers correct.
The native report reader cannot infer missing arithmetic records
from syntax when legitimate elimination is possible.

### Static task tool contract

The [external tool contract](../proof/Silver/StaticTaskToolPipeline.lean)
requires successful parsing of the original job, faithful obligation
generation, legitimate elimination of any absent scalar checks, completion
of bounded proofs and verification of the selected libraries. Compilation
must preserve the initial partition and each individual step at a safe
state. Deriving the invariant over all finite schedules is Silver's
responsibility. Completion of the verification and build steps does not
depend on the application reaching its end.

The pinned producer assigns an identity to each declared task, including
separate owners on a shared target. It records the direct protected call,
locking edge and instance for each such identity. In the supported ALI
layout each worker's direct-call row precedes its locking row. A worker's
two declaration checks have distinct rules. The five periodic range
checks identify the original body sites of the timed caller. Only
that caller has the five external time dependencies. With a waiting
peer, only the peer's globals record carries the entry call. The
relationship between these records and the program depends on
the producer's faithful generation and file format.
The [ALI reader](../src/silver_static_task_evidence.adb)
compares both phases of each unit byte for byte, including the specification
checksum and release agreement across the units. The [report policy](../src/silver_static_task_reports.ads)
requires the per-worker claims and the selected action's dependencies.
A flow warning can remove that action's own Effects claim. The independent
audit also checks the Why and SARIF records and exact original snapshots.
Its caller is responsible for identifying those snapshots in the proof job.
The [entry-body work order](evidence/protected-entries-570-20261216/README.md#what-the-evidence-establishes)
assumes the barrier at service. Neither reader interprets the entire
Why formula. A coherent replacement of a whole job with matching topology
can escape the selected comparisons. The invocation and its retained
observations must belong to the original job.

The [delivery theorem](../proof/Silver/StaticTaskDelivery.lean) assumes
that each proof invocation issues authentic, stable observations at the
selected paths. It quantifies over observations for the same generated
work and proof step count. Successful reads, suitable installation paths,
the pinned producer layout and the correspondence between normalized
records and actual diagnostics remain external premises. The worker and
claim comparisons operate on those normalized records. The raw policy,
proof of the native consumer and independent audit have the separate
roles described in [assurance](assurance.md#static-tasks-and-persistent-loops).
Publishing the executable also relies on the workspace and filesystem.

## Library-level protected object boundary

For the #417 package form, the environment task is the only caller. Ordinary
package wrappers execute at its priority. The compiler owns
[`ravenscar.adc`](protected-objects-report-capacity.md#producer-and-audit).
It uses `Profile (Jorvik)`, seven additional restrictions and
`Partition_Elaboration_Policy (Sequential)`. Together they enforce the
Ada 2022 Ravenscar requirements for the admitted fragment. The direct
private Boolean satisfies both simple and pure barrier rules. The
[selection review](evidence/protected-entries-570-20261216/repair584/profile-review.md)
explains why GNAT's internal `No_Entry_Queue` flag differs.
The generated project names the file
in `Builder.Global_Configuration_Pragmas` for proof and build. The driver checks
the exact configuration, author units and selected runtime bytes at the tool
boundaries. It writes the project once and passes the same path to both
tools. The [workspace premise](../proof/Silver/ProtectedToolNative.lean)
requires those project bytes to remain stable through both invocations.
The driver does not reread the project after either tool.
[Compiler driver](../src/silver.adb) · [Protected-object rules](protected-objects.md)

The target runtime supplies library elaboration, protected-call exclusion,
visibility of completed updates to later calls, and Ada scalar parameter
passing. On the pinned Linux target the default task priority is 48 and the
default protected ceiling is 97. The unprivileged producer runs used
`SCHED_OTHER`. Safety depends on mutual exclusion and the static ceiling
inequality. Fairness, dispatch latency and hard deadlines require further
runtime guarantees. [Runtime observations](evidence/ravenscar-feasibility-421-20261122/README.md)

The [packed endpoint](../proof/Silver/ProtectedCurrentSourceSafety.lean)
assumes the physical worker execution and return contracts described in
[assurance](assurance.md#library-level-protected-scalar-object). The
[tool contract](../proof/Silver/ProtectedToolPipeline.lean) assumes front-end
acceptance for every admitted reading, completion and fidelity of generation,
legitimate eliminations, completion of the checked bounded proof and fixed
library proof, native build and preservation and realization of observable
results. Lean's source proofs do not depend on the producer omitting a check.
The model of the driver reaches the publication stage. The actual file
publication and the binary implementation of locking remain outside this
trace.

The external producer is responsible for authentic output for the selected
job. The [ALI format](../proof/Silver/ProtectedAliFormat.lean) describes
the phase-one and final streams, the two units' identities, owner inventory,
resolved external spellings, direct targets and locking representatives.
Each expected owner has exactly one direct-call row, with targets from
the Silver symbol inventory. Each caller retaining a direct protected
target has a locking representative. The reader checks both conditions.
Each unit's two ALI copies must agree byte for byte. Bytes are nonzero
ASCII (1–127), except in the ignored tail of an absolute dependency row.
After the leading slash of an unquoted or quoted absolute path in field
two of a `D` row, bytes 128–255 are also permitted until the line feed.
Such a row cannot select the package specification. The
[installation checks](evidence/protected-objects-508-20261211/integration-review/utf8-roots-538.md)
include a quoted path with a space before the UTF-8 bytes. Both units must name
the same FSF `16.1.<patch>` release. The release word fits in 4,112 bytes
and the patch is a nonempty ASCII decimal numeral with no leading zero
except for `0`. The independent Python audit also compares the SARIF
release. [Header proof](../proof/Silver/ProtectedAliHeader.lean) ·
[Version controls](../tests/test_protected_reports.py)
The producer must identify retained original sites, including the caller
of each runtime operation. It may eliminate calls. A retained locking row
must name an original acquisition site even when the direct row no longer
lists that target. The [source-site proof](../proof/Silver/ProtectedReportSites.lean)
derives the corresponding masks from the physical reading. For a retained
getter in a statement block the producer identifies an operation in the
[site list](../proof/Silver/ProtectedEdgeFlags.lean) chosen from the block's
source traversal. The traversal fixes the original readers. The proof uses
membership in that list and does not establish uniqueness of every possible
list. Silver derives the acquisition bit and
[name buffer bounds](../proof/Silver/ProtectedAliWidths.lean) internally.
The external names must have distinct spellings.

For calls to closed Main-local routines, the [native ALI reader](../src/silver_protected_report_evidence.adb)
and [Python auditor](../scripts/check_evidence.py) check the scope,
kind and declaration order of the target. They rely on genuine producer
output for the presence of each such call in the caller's body. For
example, those checks alone allow a fabricated row from Main to an
unused local. A closed local cannot call into the package or acquire
the protected object. Calls to the runtime have a separate check against
the direct operations of the actual owner.
[Independent review](evidence/protected-objects-508-20261211/integration-review/lead-review-repairs-511.md)

The [work-order assumption](../proof/Silver/ProtectedWhyOrder.lean) describes
the supported typed Why document, spelling, layout, label locations and
at most one Main ceiling obligation. The [header matcher](../proof/Silver/ProtectedWhyLayout.lean)
retains a new opening bracket on mismatch and otherwise resets. Its
correspondence depends on the producer's typed layout. Its guarantee
does not extend to arbitrary nested JSON. The ceiling occurrence must agree with
reachability of a lock in the exported groups. The report projection assumes
faithful entity, file and ceiling rows. File opens, reads and closes must
succeed in the stable private workspace, including the directory and file
path bounds. A genuinely absent zero-obligation work order is permitted.
After a failed open, the native reader shell-quotes the path and calls
`C_System`. Only a zero status from the conjunction of the shell tests
for a nonexistent path and for the absence of a symbolic link confirms
absence. An unreadable file or dangling link fails this check. The shell,
filesystem and private directory must provide reliable, stable observations.

Silver owns receipt extraction, checksum comparison, the retained direct
call and lock check, work-order decoding and agreement with source effects.
The [source comparison](../proof/Silver/ProtectedAssessmentSource.lean)
reconstructs both readers using the same typed operations that evaluate
their byte and word transitions, file selection and checks. The
[Main gate](../proof/Silver/ProtectedDriverGate.lean) shares its operand
selectors, receipt destination and report guards with the driver rendering.
The interpretation of individual native operations, source-bound
expressions, fixed declarations and SPARK contracts still needs review.
The proof takes the raw report policy as a separate response and covers
the successful receipt projection on the supported producer layout. It does not classify every possible damaged file or
establish that the remaining native gates accepted a particular invocation.
Those claims require the native policy, its SPARK checks and the relevant
real-tool and corruption controls.

## Compiler implementation and runtime imports

All Silver-owned executable implementation is in the SPARK bodies under `src/`:
`silver`, both profile recognizers, lexical helpers, catalogue export, platform and library
snapshot helpers, both report checkers, decimal rendering, the Image model,
streaming files, theorem installer and adapter, `silver_io`, and `silver_arguments`.
GNATprove checks all bodies, their specifications, and the
host-local generated `Silver_Build`, `Silver_Image_Config` and `Silver_Library_Sources` SPARK
specifications. `Silver_Build`
contains absolute installation paths, shell-quoted paths, and the command prefix
used to invoke Alire. Verification checks their use as SPARK values; bootstrap's
choice of the installation and intended external tools remains reviewed
configuration. `Silver_Library_Sources` contains the exact selected runtime
source bytes, checked against the current installation by the audit.
The import-only SPARK specifications declare existing external
entry points; none has a Silver-owned implementation body.

| Binding in `silver_libc.ads` | Existing libc symbol | Purpose |
| --- | --- | --- |
| `C_Open` | `fopen` | Open a source, snapshot, project, or report in binary mode |
| `C_Get` | `fgetc` | Read a byte or EOF |
| `C_Put` | `fputc` | Write a byte |
| `C_Error` | `ferror` | Distinguish EOF from a read error |
| `C_Close` | `fclose` | Close a stream and detect close/write errors |
| `C_System` | `system` | Invoke the configured proof/build tools and check absence of the protected Main work order using shell `test` |
| `C_Mkdir` | `mkdir` | Create the `.silver` and native host parent directories |
| `C_Mkdtemp` | `mkdtemp` | Atomically create a unique private workspace |

The compiler retains the actual outer `system` result. Only a return
of −1 permits inspection of the calling thread's error number through the
[GNAT binding](../references/gnat/16.1/gcc/ada/libgnat/s-os_lib.ads#L1028-L1030).
The C command buffer is materialized before the call. We rely on the
supported GNAT runtimes, generated code and signal handlers preserving
that value until the immediately following read. ENOMEM is 12 on Linux
and macOS. EAGAIN is 11 on Linux and 35 on macOS. Both can reflect
allocation or process limits. Neither establishes physical memory
exhaustion. The shell and Alire can translate a descendant's failure
to an ordinary nonzero exit. No return code from those children is
interpreted as this process's error number.

The driver writes admission and failure notices using the pinned
`putchar` and `fflush` interfaces. A reported write or flush error does
not call either exit-status setter. The external calls are assumed to
respect their ordinary stream semantics. GNAT's exit setter also has
an application binding modeled with file-system effects. The driver's
separate `Exit_State` alone would therefore be insufficient if the
diagnostic path invoked that application binding. It does not. A signal,
stack failure, blocking operation or runtime abort can still preclude a
normal return or a complete diagnostic.

| Binding in `silver_runtime.ads` | Existing GNAT runtime symbol | Contract relied upon |
| --- | --- | --- |
| `Argument_Count` | `ada__command_line__argument_count` | A nonnegative, stable argument count |
| `Argument` | `ada__command_line__argument` | Return the requested argument when its index is in range |
| `Set_Exit_Status` | `__gnat_set_exit_status` | Set the process exit status |

| Binding in `silver_process_runtime.ads` | Existing GNAT runtime symbol | Behavior relied upon |
| --- | --- | --- |
| `Errno` | `__get_errno` | Return this thread's C error number immediately after an unsuccessful `system` call that returned −1 |
| `Spawn` | `system__os_lib__spawn__2` | Copy the argument values, spawn the named executable, wait and return the runtime's process result |
| `Free_List` | `system__strings__free__2` | Free each owned string and the argument list, then clear the caller's pointer |

| Binding in `silver_image_libc.ads` | Existing libc symbol | Behavior relied upon |
| --- | --- | --- |
| `C_Link` | `link` | Atomically create a hard link to the staged theorem on the same filesystem, without replacing an existing destination; zero reports success and -1 reports failure |

The two argument imports use the GNAT Ada calling convention, including its ABI
for an unconstrained `String` result. Exit-status and libc imports use the C
calling convention. The linked GNAT runtime must match the pinned compiler
family. The program imports the original runtime implementations; there are no
private C wrappers or invented implementations behind these declarations.
With assertion checking enabled, GNAT may generate a precondition-checking
wrapper for `Argument` from its imported declaration. A bodyless Silver interface
does not imply that its compiled object contains no code; this wrapper belongs
to the trusted compiler's contract expansion.

### Application process boundary

The process imports also use the GNAT Ada convention. Silver's pool-specific
access types must be ABI-compatible with `System.Strings`' access-all types for
unconstrained Strings and positive-indexed String-access arrays. Their default
heap allocation and runtime deallocation must also be compatible.
`Run_Application` allocates the list and each copied argument under SPARK
ownership rules and releases them through the existing
runtime operation; it introduces no Silver-owned unchecked-deallocation body.
The runtime copies values before its platform normalization. On the supported
Unix platforms, that operation must preserve every supplied argument byte and
boundary, including empty strings, whitespace, quotes and control bytes, without
shell interpretation. Native validation retains its actual host scope.

Immediately before `Spawn`, a Static assertion establishes exact equality
between each copied argument and the corresponding original runtime argument.
That assertion is a native SPARK obligation over the owned copy loop, not an
imported semantic assumption. The executable path is the previously checked
published path. OS argument strings cannot contain NUL; the copy loop also
checks for NUL and returns without spawning if it finds one. There is no
additional Silver command-buffer limit on this forwarding path.
Successful allocation, representable runtime
argument storage, and the OS argument/environment size and process limits remain
resource premises. Allocation exceptions may still escape the normal diagnostic
path, as with the existing compiler buffers.

The driver preserves returned statuses `0 .. 255`; other returned results map
to its infrastructure status 3. The runtime can report status 1 both for an
application exiting with 1 and for failure to execute the requested image.
Consequently the nonzero diagnostic reports the status without identifying
specified `Reject`, output failure or launch failure. Signals and other abnormal
process outcomes retain the runtime's result semantics; this is not a promise to
reproduce a child's terminating signal in the compiler process.

### Argument and I/O observations

The argument vector is modeled as immutable: neither the compiler nor an
admitted application calls the runtime operation that removes arguments, and
external mutation is excluded. Both pure argument queries observe that same
vector. Compiler exit status is an external abstract state, written through an
`Output` contract; the compiler's Main initializes it explicitly. Admitted
applications rely on GNAT startup's initial success status and use the returning
status setter on detected output failure or invalid input.
Normal startup supplies an executable-name slot in the argument vector
(`argc >= 1`); "no arguments" means no entries after that slot, so `argc = 1`.
This establishes the nonnegative count required by the imported contract.
The libc bindings conservatively share the existing, initialized
`Ada.Text_IO.File_System` abstract state with ordinary output. This records
external effects instead of silently assuming calls are pure. It does not prove
libc's filesystem, process, pointer, allocation, or termination behavior.

The SPARK file wrappers additionally record Static ghost observations beside their
actual libc calls. GNATprove establishes that a successful complete read returns
exactly the byte sequence observed from `fgetc`, followed by EOF and a successful
close. A successful write passes exactly the supplied bytes, in order, to
successful `fputc` calls and closes successfully. These contracts verify the
Silver-owned copy loops; interpreting those calls as file operations still uses
the documented semantics of the trusted libc functions. `Run` similarly records
the exact command passed to `system` and its returned status. Its postcondition
equates success with a zero status. The observations are verification state,
not additional imported assumptions.
Their dependent proof contracts and historical driver flags also use Static
erasure; real I/O, error handling and source/report gates remain executable.
GNATprove still checks those contracts, and global assertion/overflow checking
remains enabled. The [native I/O record](native-io-performance.md) describes the
change and its measured scope.

The supported libc ABI uses byte results `0 .. 255`, `EOF = -1`, and zero for
successful close/process completion. Binary `rb`/`wb` modes preserve byte values.
The file handle returned by each successful open is used for that operation's
read/write loop and close. Interpreting a complete read as a stable file snapshot
also requires the stated absence of concurrent replacement or mutation.

Existing Ada runtime services, including `Ada.Text_IO` and `Interfaces.C`, and
GNAT's generated binder, startup, linker, and runtime code remain trusted. There
is no claim that the imported C bodies or the whole operating system have been
verified in SPARK. External process completion and successful resource allocation
are infrastructure conditions rather than new Silver membership restrictions.
Detected compiler infrastructure failures use the driver's failure status;
application process results follow the boundary above. Resource exhaustion
or external runtime exceptions can still terminate the process outside that
ordinary diagnostic path.

### Image proof adapter boundary

Applications invoke a private GNATprove overlay. Its copied vendor GNATprove
finds the compiled `Silver_Image_Adapter` at its normal `gnatwhy3` location;
other support entries retain the selected vendor paths. Compiler verification
uses the original vendor GNATprove directly. Bootstrap resolves both original
executables inside the native tools directory, rejects delegation back to the
adapter, and embeds the original `gnatwhy3` path and digest in
`Silver_Image_Config`. The provenance check recomputes the overlay and binding.
Genuine matching executables, stable installations, Alire's environment and
GNATprove's relative support-tool lookup remain external premises. The generated
digest is evidence of selected configuration, not a runtime binary attestation.

The adapter uses a distinct `.silver/<host>/imagews-XXXXXX/` namespace.
After the synchronous vendor call returns status 0, it removes only the
workspace created by that invocation, unless the exact inherited environment
value `SILVER_KEEP_IMAGE_WORKSPACES=1` requests retention. Both Unchanged and
Refine paths follow this rule. Status 0 means that the vendor process completed;
its result JSON may still report failed proof obligations. Set the retention
flag to keep scratch for diagnosing those results. Adapter errors and nonzero
vendor statuses retain their workspaces. The original application model and
proof report remain in the compile workspace. A caller-supplied proof directory and its theory, session
and publication files are never cleanup targets; when the adapter creates
its own proof directory inside the new workspace, those temporary files live
through the vendor call and may be removed with it afterward. Existing
historical workspaces are never selected for cleanup.

`Silver_Image_Runtime.Environment_Value` imports the existing GNAT
`Ada.Environment_Variables.Value (Name, Default)` through the Ada ABI symbol
`ada__environment_variables__value__2`. Its contract relies on the stable
inherited environment, the vendor's unconstrained-String return ABI and
ordinary allocation/runtime behavior. The adapter does not mutate the
environment; the reviewed pinned implementation is `a-envvar.adb:223–226`,
and the selected runtime exports that symbol. This is a runtime boundary,
not a new Silver-owned implementation body exempted from verification.

Before cleanup, the adapter rechecks the full fixed Image-workspace prefix,
NUL-free path and six alphanumeric suffix characters. Without a supplied proof
directory it invokes `/bin/rm` with the direct argument vector `-rf`, `--`,
and that exact new directory. With a supplied `--proof-dir`, it instead uses
nonrecursive `-fd`, `--`, the two exact adapter snapshot paths
(`original.gnat-json` and `refined.gnat-json`), and the new directory. The
last removal succeeds only if the directory is empty. This preserves supplied
proof artifacts even if the caller's path resolves inside, or to, the new
adapter workspace; a nonempty directory remains. No shell or wildcard
interprets a path. Normal filesystem semantics and absence of hostile
concurrent replacement remain external premises. Cleanup failure retains
remaining files and diagnostics on stderr without changing the completed
native result or its JSON stream.

Adapter failures emit a fixed step-specific JSON error with `internal: false`
and exit status 3. These diagnostics identify argument, workspace, snapshot,
proof-directory, theorem-installation, refinement or native-launch failures
without asking the vendor to classify them as internal compiler bugs. All
failure gates remain fail-closed; resource exceptions retain the general
runtime boundary above. The [remediation record](review-b8f1d0b9a8-repairs.md)
tracks the implementation and its separate validation.

The adapter relies on the following invocation contract of pinned
[spark2014 `42554fc241fc`](https://github.com/AdaCore/spark2014/tree/42554fc241fcd1fdf08d3a2feccb3f86912acbc0)
and [Why3 `9390baf120ef`](https://github.com/AdaCore/why3/tree/9390baf120ef260547dfa14f08e11c890b203d9c):

| Premise | Reviewed vendor source |
| --- | --- |
| The model filename ends in `.gnat-json` and is the last argument; the adapter's selected invocation path depends on that shape. | [`gnat2why-driver.adb:601`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L601) chooses the suffix; [`1247`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L1247) appends entity arguments and then the filename. |
| A GNATprove-supplied `--proof-dir` occurs before the final model argument and names the proof directory whose theories/sessions remain available for the vendor invocation. | [`configuration.adb:3236`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.adb#L3236) adds the directory; [`gnat_config.ml:729`](https://github.com/AdaCore/why3/blob/9390baf120ef260547dfa14f08e11c890b203d9c/src/gnat/gnat_config.ml#L729) derives session paths. The adapter supplies a private directory when none is given. |
| GNATprove resolves `gnatwhy3` from its installation support path, allowing the selected overlay to choose the adapter. | [`configuration.adb:3177`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.adb#L3177) names `gnatwhy3`; [`gnatprove.adb:908`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/gnatprove.adb#L908) prepends support paths; [`configuration.ads:261`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.ads#L261) derives them from the executable location; [`gnat2why-driver.adb:1224`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L1224) resolves the command on PATH. |
| GNAT2Why consumes the captured structured result, rather than treating the child exit status alone as the result. | [`gnat2why-driver.adb:243`](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L243) ignores `Wait_Process`'s success flag and parses the result file. Adapter failures must therefore preserve the expected JSON error protocol. |

These are source-reviewed interface premises, not a binary-source attestation.
Recheck them when the vendor pin or invocation path changes.

The [producer/schema record](for-loops-image-schema.md) identifies the pinned
serialization and consumer field order. The selected-schema argument now
proves canonical determinism internally:
`JSON.Valid.encode_injective` establishes equal values from equal encodings
and independent validity witnesses for ASCII integral JSON.
`Valid.canonical_meaning_eq` then establishes equal semantic projections,
preserving decoded strings, ordered arrays and integer meaning. The proof
uses a terminating mathematical decoder, covers arrays and objects, and
retains valid signed integer token spelling, including negative zero. It
does not assert injectivity for arbitrary raw-number `Value` constructors.

The selected-schema and refinement endpoints require neither `JSON.ParserSound`
nor finite-template parsing success. This proof machinery is not a runtime
parser and establishes no native or external parser-correctness or
parsing-success result. The external consumer boundary is unchanged:
`ConsumerBoundary.InterpretedConsumer`, validity of the original typed context
and identity of the installed theory source remain required. Numeric fields
consumed as OCaml integers must still be representable, while arbitrary-precision
producer numbers retain their quoted-string representation. Matcher success,
selected template identity, insertion positions and the desired Image theorem
remain independently established premises or conclusions of the composition.
The [remediation record](review-b8f1d0b9a8-repairs.md#focused-proof-evidence)
identifies the implementation and focused checks separately from the original
delivery's external parser premise.

Completeness additionally requires a precise pinned-producer contract for all
admitted source forms: each selected Integer, String or Image theory has its
fixed normalized content whenever emitted; selected names occur at most once;
Image's Integer and String dependencies are present; and every admitted
Integer Image occurrence uses the reviewed size-12 translation. The contract
describes producer output without assuming scanner success, matcher state or
refinement.

Every admitted `Integer'Image (E)` in Main must also translate to
`Standard_String__Img.to_string (Standard__integer.attr__ATTRIBUTE_IMAGE E) 12`.
The pinned [Image translation](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-expr.adb#L20256)
passes `Max_Size_Of_Img_Attr`; its [integer size calculation](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/spark_atree-entities.adb#L593)
gives 12 for the pinned signed-32-bit Integer type. The scanner validates
selected theory templates, not every Main occurrence. This is a per-program
producer applicability premise for complete automatic discharge; recheck it
when the producer pin or admitted Image form changes. It does not assume
scanner success or the validity of the inserted theorem.

For bounded mutable integers, Image applicability closes under that same
producer contract through three evidence classes. The
[mutable source-route review](bounded-mutable-report-capacity.md#changed-routes)
shows that the explicit `Integer` prefix still selects the signed-32-bit,
size-12 translation; mutable values and anonymous constrained-object subtypes
change Main's context without changing the fixed selected library theories.
The [fixed-template and consumer review](for-loops-image-producer-review.md)
and Lean schema/refinement proofs establish the selected theory meanings.
Retained native models, focused compiles and all 22 delivery samples corroborate
the producer premises for their actual inputs. Native success is not universal
schema applicability, and fail-closed rejection alone does not establish
completeness. The per-program Main translation and original typed-context
premises above remain required. The restricted source interpretation gives the
adapter's `bodyEnvironment` evaluator its fixed model denotation. The native
full-array mapping contract and active-prefix projection are checked separately;
composing that projection directly into the adapter correspondence theorem is
the optional O5 follow-up, not a completed additional theorem. Equality of a
source pin alone is insufficient.
The [capability record](bounded-mutable-integers.md#assurance-boundaries)
separates this closure from the later B1/M1 repair checkpoint.

The complete source-route review below supplies these external properties;
generic well-typed JSON and faithful parsing do not imply them.
`ProducerSchemas.envelope`, `producer_finishes` and
`FilesSource.native_producer_finishes` derive successful initialized traversal
of the entire document and the appropriate `Finish` result. Absence of Image
alone does not establish acceptance: the scanner still checks any selected
Integer or String theory. Final combined validation is recorded in the
[capability checkpoint](for-loops-integers.md#stable-delivery-evidence).

The [complete producer review](for-loops-image-producer-review.md) records exact
constructor/template parity and the array-head argument across fixed vendor
sources as well as Main. Faithful serialization includes the intended Natural
occurrence-counter domain without wrap for the configured inputs. This is an
explicit frontend format/capacity premise: binary inspection found an unchecked
increment, so the source subtype is not a runtime enforcement proof. Stable
regular model-file length within the signed-64-bit filesystem representation
separately supplies the scanner's byte/depth room. No invented per-node sizing
theorem or additional membership limit is used.

`ImageModelRefinement` and `ImageRefinementEndpoint` derive scanner
normalization, complete selected schemas, original insertion offsets, exact
payloads, fresh node identities and recovery of every original byte.
`ImageModelTemplateValidity` provides finite valid-spelling evidence for all
three theories and both clone values. Numeric schema meanings use semantic
integer projection; the inserted clone has separately fixed exact lexemes.
`ImageModelConsumerBoundary`'s finite external interpretation applies to the
actual checked `Clone.substitutions` and the reviewed qualified primitives;
`ImageConsumerEndpoint.RefinedDocument.consumer_instance` joins the resulting
signature and Image assertion to the actual inserted occurrence. Neither
arbitrary raw numeric strings nor arbitrary trees with the same decoded role
rows are assumed to be accepted by the consumer. The
[delivery checkpoint](for-loops-integers.md#stable-delivery-evidence) records the
final input-specific audits and independent source/semantic review.

The reviewed producer serializes a `Natural` occurrence counter, whose maximum
on the selected hosts is 2147483647, rather than internal `Why_Node_Id` values.
The adapter checks that full input range and reserves 2147483648 through
2147483670 for its 23 nodes. The 64-bit OCaml consumer retains signed 63-bit
integers; all inserted values fit its 4611686018427387903 maximum. Complete
schema matching also fixes clone alias/import scope; ID freshness alone does
not establish name resolution or semantic validity. Faithful external typed
conversion, qualified-name resolution and predefined primitive meanings remain
part of the existing frontend/tool boundary, without exempting Silver-owned
source or transformations from verification.

The finite consumer composition must also interpret the actual clone/include
constructors, five substitutions, alias scopes and qualified names under the
[reviewed consumer routes](for-loops-image-producer-review.md#finite-consumer-constructor-and-name-interpretation).
Its primitive-meaning contract refers to those exact predefined symbols and
contains no Image assertion, matcher/adapter acceptance or proof-success fact.
Silver derives the returned signature's equality with the predefined signature
and then applies the independent size-12 theorem. A role decoder over fixed
syntax is only one input to that composition.

The adapter uses the same direct-spawn ABI and immutable argument vector as
`Run_Application`. Native Static loop invariants and the assertion immediately
before `Spawn` establish the exact forwarded vector: every original argument is
preserved except the final model pathname when refinement is selected. A
`--proof-dir` pair is appended only when the caller supplied no proof directory.
The selected original executable receives those arguments without a shell;
statuses 0 through 255 are propagated and other results become infrastructure
failure. Source review checks the option selection and call ordering separately
from those proved copy properties.

`Ensure_Theory`'s successful postcondition establishes a complete, closed read
of exactly `Silver_Image_Theory.Theory_Text`. Both successful source paths read
`Directory & "/_theories/silver_image.mlw"`. If installation is needed, the body
writes the complete constant into a private directory on that filesystem,
publishes with non-replacing `link`, and rereads the selected destination even
if another invocation published first. A conflicting theorem remains unchanged
and fails the byte comparison. The driver calls the native prover only after
successful installation and model refinement. The exact theory constant,
scanner and byte-splice have their own semantic/source correspondence; this
installer postcondition and driver ordering do not claim a general filesystem
or CLI theorem.

Reading those observations as the bytes subsequently consumed by GNATprove
requires faithful libc reads/writes/close/link, stable model and theorem files
after their successful checks, and sufficient resources. The unchanged-model
route preserves the original model argument under the same stable-file premise.
These are the existing physical filesystem and tool boundary, now applied to
the added proof artifact. They do not authorize modifying the author's source
or removing native obligations. The [Image record](for-loops-integers-image.md)
separates native probes and proof evidence from the milestone's complete audit.

## Literal-output boundary

The admitted `Silver_IO.Put` and `Silver_IO.Put_Line` wrappers are Silver-owned
SPARK. Their public `String` parameters have no precondition. An executable length guard handles
arguments exceeding 4096; membership bounds each admitted expression by counting
every literal and static-name occurrence, plus the current path's maximum length
for its dynamic occurrences. Every repeated reference contributes its length
independently. Assignments preserve the initialized object's fixed bounds on
every path that reaches them, including after earlier branch updates. GNATprove verifies the same runtime input bound for values selected by
`Silver_Arguments`. It verifies
initialization, arbitrary String lower bounds, byte-loop bounds and a
conditional success postcondition. Static observations record accepted bytes,
flush success and whether the entire requested effect succeeded. GNAT erases
this state and its assertions while GNATprove verifies all their obligations.

| Binding in `silver_output_libc.ads` | Existing symbol | Relied-upon behavior |
| --- | --- | --- |
| `Put_Byte` | libc `putchar` | Writes the supplied unsigned byte to C stdout and returns that byte on success; EOF reports failure. |
| `Flush` | libc `fflush` | A null pointer flushes open C output streams; zero reports success. |
| `Set_Exit_Status` | GNAT `__gnat_set_exit_status` | Stores the process status used when `Main` returns; returns normally without flushing or terminating the process. |

These C-convention imports use the conservative, initialized
`Ada.Text_IO.File_System` abstract state, conservatively grouping status
effects with output state. The compiler driver
separately models its own status through `Silver_Runtime.Exit_State`. Guarded
applications also select that interface for the argument queries, but their
reachable status-setting calls use only `Silver_Output_Libc.Set_Exit_Status`.
The two declarations therefore do not introduce two independent physical status
variables. `System.Null_Address` denotes the C null pointer on the
supported GNAT ABI. There are no new C implementations or SPARK-off wrappers.
The reviewed interface token shape is pinned by the audit and checked in Lean.

Each byte write and `fflush(NULL)` result is checked. Put_Line also checks its
appended LF write; Put omits LF. Both flush even an empty Item. Success means
all reported success; completion means host-stream acceptance, not reader
consumption or durable storage. On any detected failure the wrapper calls the
ordinary status setter with 1 and returns immediately. It makes no further
output request within that call. Main continues with following statements and
calls, which do not reset an earlier failure status. Success leaves the current
status unchanged; GNAT initializes it to success. Standard GNAT startup,
finalization and status propagation are external assumptions; finalization may
flush buffered output. Partial output is possible, and the accepted-byte trace
need not equal physically visible output.

This replaces the earlier libc `exit` import, whose absent `Program_Exit`
contract incorrectly described process exit as noncompletion. The new import
performs a terminating status assignment (`Always_Terminates => True`). No
abrupt program exit is modeled or hidden, and application authors need no
program-exit annotation. Wrapper return alone does not imply output success.
Output calls can be followed by further statements and calls. The sequence
effect proof concatenates accepted bytes in call order and preserves failure
status across successful later calls. Reject may occur within argument-shell
sequences and branches; it sets failed status and returns, without ending the
path or justifying later unsafe operations. No failure is treated as successful
completion of the requested effect.

Physical effects rely on faithful statuses, initialized standard output, no
concurrent writers or stream rebinding, and ordinary GNAT finalization. Healthy
execution requires output capacity and external progress. The blocking `putchar`/`fflush` imports
and wrapper use `Always_Terminates => False`; a blocked device need not progress.
SIGPIPE or another environmental failure may terminate the process before a
call returns, so only detected failures have the specified status 1. Storage
exhaustion and external interruption remain outside verified source behavior.

The Lean model interprets completed external replies, ordered wrapper actions,
and ordinary `Main` completion. Each successful call contributes its bytes plus
LF; each failed call contributes a prefix and status 1. The whole sequence trace
need not be a prefix under failures. Physical delivery,
blocking and signals retain the premises above. See the
[Hello World repair record](hello-review-repairs.md), historical
[runtime experiment](hello-runtime-experiment.md) and
[assurance argument](assurance.md).

Common String expressions use the same wrapper and external imports. Every
initializer, assignment RHS, comparison operand and output has one through
sixty-four literal/name leaves, with parentheses and repeated dynamic references
allowed under its affine length bound.
Ada's predefined String `&` preserves operand byte order and associates to the
left unless parentheses specify another grouping; this does not prescribe operand
evaluation order. Each intermediate length
is bounded by the checked total. Literal/constant evaluation and ordinary
mutable/dynamic concatenation use the approved Ada/GNAT semantics, including
index bounds. The verified argument wrapper normalizes its returned lower bound
to one. Initialized objects and their copies retain fixed one-based bounds under
assignments whose exact lengths agree throughout their reachable path, including
length equality established by a predicate. Storage for intermediate values and
the trusted runtime
remains environmental; a result-length bound is not a storage guarantee.

## Command-line boundary

`Silver_Arguments` is Silver-owned SPARK. Its pure
`Input_Is_Valid` and `First_Or_Default` functions observe the same immutable GNAT
argument vector. Zero arguments is valid and selects the literal default. One
argument is valid exactly when its length is at most 4096 bytes and every byte
is printable ASCII (32 through 126); an explicitly empty argument is valid and
remains empty. Extra arguments, unsupported bytes and oversized arguments are
invalid. There is no truncation or successful fallback for invalid input.

`First_Or_Default` has no caller precondition. Its executable guards and proved
postcondition ensure a bounded, printable result with lower bound 1 for every
default and input vector under the import contracts. Extended return objects
copy values into `String (1 .. Item'Length)`, preserving bytes. GNATprove proves
this normalization in owned SPARK; it is not an assumed bound on imported Strings.
The postcondition also establishes an empty result for invalid input. An invalid
default with no arguments likewise produces an internal empty String; source
membership ensures admitted defaults satisfy the library domain.

The path checker tracks invalid input separately, using its empty initializer
value. Every admitted invalid-input execution must call Reject and must make no
output call. A validity query or a positive selected-input length can exclude
that case from a path. Reject returns after setting status 1; following statements
remain subject to the same safety and no-output requirements. An explicitly
empty valid argument is still distinct and may produce one LF in an undecorated
output program under healthy conditions.

Length comparisons and short-circuit predicates establish each body expression's
reachable length interval. Decimal/based literals in 0..4096 and name Length
operands are admitted as specified in [language.md](../language.md); a numeric
exponent has a separate 4096 bound to limit frontend work. Every initializer
executes before these facts and must fit the full 4096-byte input domain. A body
expression's static length plus each dynamic occurrence's selected length must
fit 4096 on every path reaching it. Valid input may be rejected by the written
program, including a smaller capacity rule; this never truncates or silently
changes the library input domain. Runtime concatenation uses owned lower-bound
normalization and predefined String semantics, rather than assuming all operands
are compile-time constants.

The wrapper uses the existing `Silver_Runtime.Argument_Count` and `Argument`
imports above. Its count checks establish each argument-index precondition.
The immutable-vector premise makes their `Global => null` declarations
appropriate for both pure queries. Interpreting the returned String as the
exact process argument uses the existing GNAT unconstrained-String ABI and
runtime semantics. These are approved external implementations; no new import,
C implementation or SPARK-off wrapper was introduced for this capability.

GNAT retrieves the complete unconstrained String before Silver checks its
length. The 4096-byte language bound is not a bound on the runtime allocation
needed to retrieve an oversized argument. Adequate storage, normal startup and
faithful runtime calls remain environmental premises. `Reject` performs an
ordinary status assignment, not libc process exit. The successful argument
branch may contain multiple output calls; their returning failures and progress
assumptions remain as specified above.

A launch with no executable-name slot (`argc = 0` and a non-null argv vector)
falls outside the startup premise: GNAT's runtime computes `argc - 1`, violating
the imported `Natural` result contract. The independent macOS review observed
status 1 and no output for that launch. This is a recorded observation outside
the contract, not a portable fail-closed guarantee or another admitted input
case. See the [review record](command-line-review-repairs.md).

The typed Lean wrapper model's whole-body rendering is checked against the
authoritative `Silver_Arguments` body, and the bridge checks the query,
postcondition and import declarations. The composed Main argument must connect
initialization, path predicates and selected output/assignment/rejection effects to this same
immutable-vector model. Interpreting the fixed library and Main nodes as Ada
still uses the reviewed frontend and GNAT premises. See the
[assurance argument](assurance.md#command-line-initialization-and-path-validity) and
[capability record](command-line.md).

## Audit of the boundary

`scripts/check_evidence.py` enumerates all Ada source units under `src/` and
`.silver/<host>/generated/`, requires fresh `.spark` reports, and checks each
owned entity. Full implementation entities must have `all` SPARK coverage.
The approved OS/runtime import declarations above may have `spec` coverage.
Their enclosing package declarations and any
flow/proof diagnostics are still audited; a package initialization error is not
waived because the package contains imports.

The auditor pins the complete imported declarations and contracts using SHA256
of their tokens, preserving quoted external names and excluding only comments
and whitespace outside strings. It also rejects a corresponding `.adb` body.
Changing a binding, contract, or external symbol therefore requires deliberate
review of this boundary and an updated pin. These pins protect the reviewed
interface; they are not proofs of the runtime implementations.

The report model and Image file observations instantiate the vendor's functional
infinite sequence for `Character`, with logical equality. The report instance
is inside a `Ghost => Static` package; `Silver_Image_Files.Bytes` is used by
Static observations and byte-splice contracts.
The auditor separately identifies the reviewed vendor entities and source
locations generated by that exact instance. Their `spec` coverage relies on
SPARKlib's contracts; every Silver-owned model, observation and proof helper
still requires `all` coverage. The instance shape is checked so this treatment
cannot silently extend to a different element type, equality or executable use.

GNATprove interprets the selected `SPARK.Big_Integers` operations as mathematical
integers, as documented in the
[pinned Big Numbers Library description](../references/spark/16.1/docs/ug/en/source/spark_libraries.rst).
The installed alias uses `Ada.Numerics.Big_Numbers.Big_Integers`. Its exact
`function Is_Valid is assumed to return True` diagnostic at the reviewed vendor
declarations records this tool premise. The evidence checker counts it separately
from proved checks, matches its JSON and SARIF representations, and restricts
dependency references to reviewed vendor operations. This is neither a proof of
the vendor implementation nor permission to assume a Silver-owned obligation.
Other validity messages, source suppressions and unproved checks remain rejected.

`Silver_Image_Files.Counts` instantiates the same vendor
`SPARK.Big_Integers.Signed_Conversions (Model.Byte_Count)` for Static byte-splice
observations and contracts. Its `To_Big_Integer` and `From_Big_Integer`
operations inherit the pinned vendor mathematical-integer interpretation; Silver
does not claim to prove their runtime bodies. The evidence classifier must check
the actual `Counts` source instance and type argument, then match the exact
qualified entity names and both declaration origins: `a-nbnbin.ads:82:16` and
`a-nbnbin.ads:85:16`, each instantiated at `silver_image_files.ads:16:4`.
Only these exact vendor operations receive the existing `spec` treatment;
`Counts` itself and all Silver-owned observations, helpers and bodies retain
`all` coverage and complete obligation/diagnostic checks. This documents
completeness of the existing SPARKlib classifier, not a new trust exception or
Oracle amendment. The missing classification found by the original native audit
is tracked in [#48](https://github.com/berkeleynerd/silver/issues/48), with its
repair and validation disposition in the
[delivery review](reviews/review-410ed2c.md#native-audit-findings-and-repaired-validation).

All actual flow/proof checks must be discharged. The audit rejects skipped
analysis, `pragma Assume`, justified checks, unproved checks, missing coverage,
failed invocations, and source-suppressed diagnostics. The source-policy lexer
rejects unsupported bytes throughout compiler files, including comments, and
distinguishes qualified expressions from character literals. It pins the
reviewed GPR token shape and checks permitted assumption edges to owned or
explicitly trusted callees.

The compiler source policy permits only the complete
`pragma Annotate (GNATprove, Hide_Info, "Expression_Function_Body", F);` form
in `silver_library_reports.adb`, where `F` is `Raw_List_Spec`, `List_Spec`, `Initializer_Message`,
`Raw_Initializer_Message`, `Procedure_Output_Message`,
`Raw_Procedure_Output_Message`, `Termination_Policy`, `Initialization_Policy`,
`Initialization_Index_Model`, `Raw_Initialization_Index`, `Diagnostic_Message`,
`Raw_Diagnostic_Message`, `Output_Message`, `Raw_Output_Message`,
`Formal_Advisory_Message`, `Raw_Formal_Advisory_Message`, `Object_Policy`,
`Raw_Object_Policy`, `Dependencies_Spec`, `Raw_Dependencies_Spec`,
`Application_Metadata.Valid` or
`Application_Metadata.Owned_Views_Match`. The last two qualified forms keep the
metadata guards abstract while `Audit_Normalized_Report` uses their identical
arguments in its executable guard and `Object_Policy`. Their definitions remain
proved in the metadata unit. `Mixed_Object` hides the raw and normalized
dependency predicate bodies locally while consuming the proved
`Mixed_Dependencies` equality; `Audit_Normalized_Report` hides the normalized
body while consuming the complete `Dependencies_OK` result contract. These
controls change proof expansion, not guards, contracts or accepted reports.
The record classifiers
use their existing proved helper equalities without expanding the quantified
message checks, nested witness policies or recursive initialization-index search.
The runtime and text-model diagnostic branches share `Diagnostic_Message` over
their corresponding field and entity observations. `Mixed_Diagnostic_Message`
establishes its equality with the raw predicate from the existing string and
classifier contracts. Its full typed domains include malformed/missing spans and
all metadata values; no new source-membership or record-acceptance premise is added.
The pinned [SPARK 16.1 annotation guide](../references/spark/16.1/docs/ug/en/appendix/additional_annotate_pragmas.rst)
documents this caller-local form: it removes the expression-function body from
the caller's proof context. It supplies no assurance fact, changes no domain or
contract, and leaves every obligation required. The lexer checks the full
statement and case-sensitive string; other Annotate pragmas and all existing
assumption, suppression and check-policy exclusions remain rejected. This
compiler-owned proof annotation does not change Silver application pragma rules.

Compiler verification uses full flow/proof, all reports, warnings/checks as
errors, level 2 and bundled `cvc5,z3,altergo`. The per-prover settings are
`--timeout=60 --memlimit=4000`. Linux enforces the 4,000 MiB address-space
limit. Worker count is configurable and defaults to the available managed
allocation.
The normal full and incremental compiler runs select a host-local solver
cache by the complete proof options and the Alire lock. A budget change
therefore selects a separate directory even when the solver wrapper would
reuse a cached resource failure. Focused runs already isolate the cache
under their proof options. GNATprove remains responsible for matching proof
tasks and results within each directory. Exploratory commands use separate
output and cache paths.

`dev.py prove --full` forces unit analysis and removes old report outputs before
the run, while retaining solver/session caches. Only scheduling, the managed
cache and validated output subdirectory vary; semantic proof flags remain fixed.
The audit cross-checks `.spark` obligations and diagnostics against SARIF
and the text summary; a zero process status or empty SARIF results is insufficient.
This complete audit permits native proof-result reuse and does not demonstrate
uncached performance. Optional `dev.py prove --cold` implies full validation in
a unique fresh output/session/cache workspace. It preserves ordinary warm state
and other hosts' artifacts, rejects custom `--subdirs`, and prints the separate
evidence path.

Direct exploratory `gnatprove` invocations through `dev.py tool` require
`--subdirs=explore` or `explore/<name>` and cannot write to audit-managed solver
caches. Help and version queries are exempt. This guard prevents ordinary
command mistakes; it does not inspect arbitrary wrapper commands or authenticate
against a hostile process with filesystem access. It introduces no proof gate
for ordinary builds.

`scripts/proof_provenance.py` records the host, effective command, source and
project bytes, generated configuration, Python scripts, Alire settings/lock, and
selected tool identities before proving. After successful coverage auditing it
requires unchanged inputs/tools and binds report hashes in a completed manifest.
The command-line auditor requires this manifest. This distinguishes current
native evidence from retained reports for another tree, configuration, or host;
it is local provenance, not an authenticated build attestation. Default
incremental `dev.py prove` keeps sessions/reports and invalidates the prior
completed full-audit manifest. It supplies developer feedback without claiming
a new full audit. Build commands do not require this evidence; binary and
comprehensive per-program attestations are deferred under the
[development policy](../development.md).

Two optional limitation diagnostic codes are explicitly classified:
`contracts-recursive` and `numeric-variant`. The authoritative
[SPARK 16.1 proof-limitations documentation](../references/spark/16.1/docs/ug/en/source/proof_limitations.rst)
states that these constructs can be used safely. Their contracts or expression
bodies may be unavailable on recursive calls inside assertions, which removes
information available to the prover. The related obligations must still prove.
GNATprove marks these disabled-by-default notes as externally suppressed in
SARIF; the auditor permits that exact representation for these two codes and
counts them. It permits no source suppression or failed obligation through this
exception. The [workflow record](proof-workflow.md) preserves its baseline
counts; current capability validation is in [copy-values.md](copy-values.md).
Earlier evidence remains in [greeting.md](greeting.md), [command-line.md](command-line.md) and
[command-line-review-repairs.md](command-line-review-repairs.md).

The complete compiler audit also classifies the exact `array-initialization`
information warning in `silver_output_profile.adb` and
`silver_protected_report_evidence.adb`, each in its own report. In the
[protected reader](../src/silver_protected_report_evidence.adb),
`Reaches_Singleton` initializes the entire `May_Lock` table to `False`
before updating the prefix in declaration order. The loop invariant checks
the result for each visited routine. The pinned
[flow-limitations documentation](../references/spark/16.1/docs/ug/en/source/flow_limitations.rst)
and [producer assessment](reviews/review-scalar-guard-array-initialization-advisory-20261026.md)
establish that failed heuristic recognition withholds an initialization fact;
it does not assume initialization or omit a check. The classifier requires the
reviewed compiler unit, exact JSON/SARIF metadata and matching diagnostic
coverage, counting these notes separately from discharged obligations. Its
external-suppression marker identifies the disabled-by-default information
warning. Source suppression remains forbidden. Application Main has a
separate rule for the same diagnostic. Every initialization, safety and
coverage check remains required.

Separately, the compiler audit classifies the exact `operator-reassociation`
portability advisory under the existing pinned-GNAT boundary. The pinned
[SPARK portability guide](../references/spark/16.1/docs/ug/en/appendix/portability_issues.rst)
states that GNATprove follows GNAT's arithmetic association; the
[SPARK language reference](../references/spark/16.1/docs/lrm/source/names-and-expressions.rst)
states that GNAT does not exercise Ada's permission to reassociate these
operators. This is an agreement about the fixed compiler's meaning, distinct
from annotations or limitations that reduce available proof information. It
does not establish portability to other Ada compilers.

The permitted compiler origins are `silver_function_bindings.ads`,
`silver_procedure_bindings.ads`, `silver_library_reports.adb`,
`silver_protected_report_evidence.adb` and `silver_output_profile.adb` in
their own reports. The output-profile report can also carry either imported
bindings specification. The protected reader computes the inclusive end
of a label or file prefix as `P + Length - 1` in `Ceiling_Goal`. Its range
checks are still required. The classifier requires the exact message,
native field set, warning/trivial metadata, positive integer location, unknown
status, empty tree and empty suppression string, together with the exact
matching SARIF open/warning record and producer-generated external marker.
Diagnostic multiset equality preserves repeated imported-spec occurrences.
These compiler advisories are counted separately and contribute no discharged
checks. Other compiler origins, source suppressions, justifications and failed
or missing obligations receive no allowance.

The [ordinary-operator extension](scalar-expression-calls.md) separately admits
this exact advisory in application reports owned by Main (`main.adb`) or the
selected package body (the physical workspace stem plus `.adb`). It adds
ordinary Integer syntax under the same pinned association premise; proof switches and
trusted dependencies remain unchanged. The native classifier uses the existing
record-field and projection policy. The Python evidence auditor additionally
requires the exact producer field set and matching native/SARIF diagnostic
multisets. This application allowance contributes no discharged check and
permits no failed obligation, authored suppression or justification. The
package body can also carry the reviewed Image advisory. Array-initialization
advisories remain excluded from package reports.

## Source identity and program proof evidence

The compiler reads the author's source as bytes and decides membership before
calling a prover. It uses `mkdtemp` to allocate a fresh private workspace with
mode 0700, validates the returned path, and writes a byte-for-byte `main.adb`
snapshot. A generated GPR project names that source explicitly and enables Ada
2022, assertion checking, and overflow checking. It supplies no replacement Ada
source or hidden contracts.

The compiler compares the snapshot with the admitted bytes after writing it,
after verification, and after compilation. Both GNATprove and GPRbuild receive
the same generated project. Original user paths are used by file operations and
are never interpolated into shell command text. Failed I/O, missing or incomplete
reports, changed snapshots, and unsuccessful tools prevent a success result.
Regression tests exercise these failures using the actual SPARK executable.

The working catalogue has null and two statement shells: static and argument
input. They share ordered declarations, bounded String expressions and nonempty
statement sequences. Identifier parsing excludes reserved/shadowing names and
binds complete names ignoring ASCII case. Argument-bearing shapes protect
`Silver_Arguments` for every declaration. Expression initializers evaluate
literals and earlier initialized bindings before body predicates. Constants and
mutable objects retain their own snapshots and fixed bounds. The native array's
341 entries follow from the source bound and twelve-byte minimum declaration,
without another language count limit. This is not a general verified Ada name
resolver.

Assignment requires exact length agreement with the target on every reachable
input under Ada RM 3.3.1/5.2. Equal static lengths, the same symbolic input length
or path-established equality can justify it. Constants cannot be targets.
Self-copy is legal, and the target need not occur in output. Current reads observe
the selected branch's store; earlier declaration copies remain unchanged by
later writes to their source. Dynamic aliases keep their initial length even
when their bytes change. Predefined String equality/inequality compares complete
initialized values and preserves case; unequal lengths compare unequal.

The original immutable argument initializer stays first and unique. Nested
conditionals, `elsif`, optional `else`, String/length predicates and short-circuit
logic feed a conservative path analysis. Valid lengths use an interval, invalid
input is tracked separately, and joins preserve facts true on all incoming paths.
Assignment preserves length facts; the analysis does not retain arbitrary mutable
byte equalities or disjoint length sets. Every invalid-input execution must
reject without output, including paths without an explicit validity query.
Reject is a returning status effect, so rejecting one arm cannot justify an
unsafe expression after a join. No new runtime operation or external dependency
is introduced. Context alternatives and extra initializer-call placements remain
later work. [branches.md](branches.md) tracks the final integrated checkpoint.

#### Standard input

The [bounded line form](../language.md#bounded-local-line-input) owns
standard input exclusively. The verified child calls the unverified
POSIX `read` symbol through [Silver_Input_Libc](../src/silver_input_libc.ads).
The LP64 C binding passes descriptor 0 as `int`, the address of one
writable `unsigned char` and a `size_t` count of 1. The signed result
fits C `long`. On a return of 1 exactly one byte has been consumed
and written. A return of 0 signals EOF. The reader treats any other
return as an error, including interrupted or nonblocking reads. It
does not retry or interpret `errno`. The external call must respect
the buffer extent, calling convention and modeled file-system effects.

The environment supplies the actual byte stream, including any
terminal line discipline or redirection. Assume stable descriptor
ownership, no competing readers or descriptor reassignment, and
no asynchronous termination by a signal. The operation can block
indefinitely. The 112-attempt bound applies per application call.
The first EOF permanently closes this reader to more requests,
including at a terminal where later input could otherwise be read.
The output and process-status assumptions still apply. A completed
flush gives no guarantee of human receipt. The model makes no claim
about latency, keystroke order before terminal processing, network
framing or confidential input.

#### Runtime selection

Every output composition selects the verified `Silver_IO` and
`Silver_Arguments` specifications/bodies and the `Silver_Output_Libc` and
`Silver_Runtime` interfaces. Their source
bytes are read from the explicitly configured checkout source directory,
compared with the exact expected bytes embedded in the compiler, then copied
to its private workspace and rechecked after capture, proof and build. Bootstrap
generates the bindings; compiler audits reject stale bindings and Lean checks
the authoritative files. Refresh bootstrap, rebuild and both audits after edits.
This assumes a compiler built from those audited inputs; binary attestation
remains deferred. The generated project explicitly selects `main.adb`, those
six files and, for package applications, the selected specification and body.
For the line reader it adds `silver_io-input.ads`, `silver_io-input.adb` and
`silver_input_libc.ads` under the same capture and equality checks.
It excludes caller-planted library replacements. The [protected route](#library-level-protected-object-boundary)
also selects the compiler-owned configuration for proof and build.
Null programs select no library files.

`Silver_Reports.Complete_Null_Proof` checks the GNATprove 16.1 `.spark` format for
completed proof progress, no stop reason, precisely one fully SPARK entity, and
empty flow, proof, skipped-proof, `Assume`, and warning/error lists. Zero checks
are expected for null alone on this driver route; entity coverage prevents
accepting an empty analysis merely because it has no failures. Every output
shell now uses the source-selected application policy described below.
Null retains the original raw-file reader and its 262,144-byte recognizer limit;
its separate text policy is not applied to projected report bytes.

GNATprove establishes the checker's exact functional contract:
`Complete_Null_Proof'Result = Recognizes_Null_Report (Report)`. The independent
specification describes whitespace filtering, quantified substring occurrence,
and the first matching `spark` prefix's single numeric-key entity shape.
Recursive equal-input lemmas establish that equal string values give the same
recognition result even when their prover representations differ. This proves
the owned format recognizer; interpreting those fields as proof evidence still
depends on the genuine producer described below.

The recursive mathematical report specifications and the assertions that refer
to them use `Ghost => Static` and the `Static` assertion level. GNAT erases those
proof-only computations, preventing recursive stack growth during report
processing. GNATprove still verifies all obligations of this report unit,
including its refinement contract. The executable checks and global
`-gnata`/`-gnato` switches are retained. Retained application audit data has a
268,435,456-byte capacity after the streaming projection; runtime reports retain
their separate 262,144-byte bound. The projection uses the producer's byte-oriented
JSON token grammar and trusts its encoding of raw non-ASCII string bytes;
it does not add a UTF-8 validator. A native
negative experiment with a deliberately false static contract fails verification
as expected; see the repair record for this and maximum-size runtime tests.

This checker relies on a genuine report produced by the trusted GNATprove 16.1
invocation in that fresh workspace. It is a checker for that producer's known
format, not a general JSON parser or an authenticator for adversarial report
text. It does not prove that arbitrary fabricated or duplicate-key JSON has the
same interpretation. The tool implementation, report provenance, filesystem,
and absence of hostile concurrent replacement inside the private workspace are
part of the external trust assumptions.

For output, `Silver_Library_Reports.Complete_Runtime_Proof` additionally audits
the four common library reports. The input form additionally requires the
child implementation and its single-import interface. The reader's sites
are fixed by [Silver_Input_Reports](../src/silver_input_reports.ads).
The policy checks immediate required fields, completed analysis,
no skipped checks, `pragma Assume` or warnings; approved dependency predicates,
exact selected
entity coverage and each flow/proof record. The IO report requires package and
`Put` and `Put_Line` coverage, nonempty checks and a proved postcondition for
each operation, including when the application calls just one of them. The
Arguments report requires package, both queries, `Reject` and private
`Is_Message` coverage, nonempty checks and a proved `First_Or_Default`
postcondition. Both interface reports require full package coverage and
specification-only coverage for exactly their three imports each. Its bounded
scanner handles quoted/escaped strings
and nested metadata with a fixed stack, without executable recursion. It rejects
duplicate audited fields and malformed checked records. There is no fixed
historical obligation-count threshold.

GNATprove verifies scanner safety and equality of acceptance to the independent
Static ghost `Runtime_Report_Policy` and source-selected
`Application_Report_Policy`. The ghost
policies independently specify byte scanning, fields, array traversal, coverage,
assumptions and record acceptance. Their meaning as verification evidence uses
the reviewed pinned-producer format. Native tests exercise genuine reports and
mutations. This closes the owned policy-refinement gap, not the external
obligation-generation or report-provenance premise.
Unrecognized metadata is skipped within bounds. Neither checker authenticates
arbitrary JSON or replaces trusted GNATprove completeness and provenance.

For standalone/Main reports, `Complete_Application_Proof` takes an `Application_Kind` derived from the same
source grammar used for admission (static, argument, assigned or selected
output), the source bytes, and the declared function/procedure metadata. Its
independent ghost policy and executable traversal require completed analysis,
full coverage of Main and every declared local subprogram, including unused
ones, and no skipped/assumed/suppressed checks. Each emitted value or
bounds check must be proved/info `VC_RANGE_CHECK`, `VC_LENGTH_CHECK`,
`VC_OVERFLOW_CHECK`, `VC_DIVISION_CHECK` or `VC_INDEX_CHECK`,
with prover completion, filename `main.adb`, the exact Main or declared local
subprogram entity and a positive location. Static folding may eliminate
all such checks. A [protected application](protected-objects-report-capacity.md)
also requires one proved `VC_CEILING_PRIORITY_PROTOCOL` at the Main
declaration exactly when a retained acquisition of the selected object is
reachable from Main. The producer must faithfully identify retained calls,
locks and applicable arithmetic checks. All four kinds require Main and every
declared local function and procedure. Runtime entities must be a subset of the
unit's source-derived direct operations, combining Main's own operations with
those of its owned procedures, including unused bodies. Static/assigned kinds
can therefore retain a helper's Input_Is_Valid or Reject reference without a
Main argument initializer. Producer elimination may remove runtime references;
the claim-owner and required-Main rules below govern which subsets are accepted.
A path can establish validity without a query; a shell need not output. Entity
identity, uniqueness, source location and complete owned coverage are checked
for every accepted subset. Every dependency must name an approved entity and claim;
local subprogram dependencies permit only effects and absence-of-runtime-error
claims, while the selected runtime permits its documented postconditions too.
The `--no-inlining` route analyzes each local body over its full formal domain.
Each function requires its exact successful `SUBPROGRAM_TERMINATION` witness.
Each procedure `out` formal requires exactly one successful `UNINITIALIZED`
flow/info record `initialization of "NAME" proved`, with its exact declared
owner and formal spelling, `main.adb`, a positive location and no suppression
or justification. No corresponding procedure termination record is required
or supplied; `in out` formals require no output-initialization witness.

The procedure runtime-effects extension separates per-unit direct runtime
references from Main's own direct references and callee transitive effects.
Unused owned procedures remain in the required application inventory with their
resolved direct callees. Only the five admitted APIs with exact runtime-specification
identities and positive locations are eligible. Native elimination may remove
runtime references, including Main's, independently of retained owned bodies.
If Main's own runtime claims survive, its source-written acquisition and direct
Reject, where present, remain required. If those claims are all eliminated,
only the independently source-backed owned-procedure subset may remain.
Transitive effects do not grant additional runtime imports; package code cannot
acquire input. Application reports supply no runtime implementation coverage.
The separate four runtime reports cover all six selected runtime source files
and require the Put, Put_Line and First_Or_Default postcondition witnesses,
nonempty implementation proof/flow lists and original source identities. Both
auditors retain these requirements even when summary totals are internally
consistent. The [extension delivery record](procedure-runtime-effects.md#delivery-assurance-and-validation)
links complete Linux x86-64 native and Lean/actual-source assurance, regression
applicability and independent acceptance. Procedure values, private writes and
ordered events come from one invocation under the caller's actual immutable
argument world. Public source endpoints retain their source-reader,
interpretation and external-tool premises; the checkpoint adds no trusted
assumption. Retained producer observations keep their original scope.

All output kinds permit finite lists of exact `INEFFECTIVE` initializer advisories:
`initialization of "NAME" has no effect`, with the checked identifier grammar.
Only assigned/selected kinds additionally permit the exact `unused assignment`
message. All four kinds also permit the exact `INEFFECTIVE` message
`statement has no effect` and `DEAD_CODE` message `this statement is never reached`,
observed for statically known comparisons. These flow advisories require warning
severity, flow provenance, `main.adb`, the exact Main or declared local-subprogram
entity, positive locations and no suppression or justification. There
is no separate advisory-count cap. Initializers still establish bounds when
their bytes are unused; these messages do not waive safety checks. Legal names
such as `Dummy` or `Unused_Result` may make GNATprove omit a diagnostic.
Repeated-output advisories are restricted to the exact `INEFFECTIVE` message
`"NAME" is set by "OPERATION" but not used after the call`, where OPERATION is
`Put` or `Put_Line` and NAME is one of
`Written_Count`, `Flushed`, `Succeeded` or `Written_Bytes`. All provenance and
suppression checks also apply. Procedure runtime effects additionally allow
these four ghost targets to name an eligible source-declared procedure with
syntactic transitive output. The callee spelling is exactly its declaration's;
Main may call local/imported routines, and a procedure may call an earlier
owned routine in the same unit. Direct Put/Put_Line messages require the owner's
own direct operation; an eligible procedure-call owner must be output-capable.
Functions and package roots are excluded. A unit loading Silver_IO through its
Silver_IO or Silver_Arguments context uses the four bare spellings; otherwise
only the lowercase qualified `silver_io.*` spellings are accepted. These checks
bind names and eligible scope/order, not exact source call sites or graph edges.

The exact flow/warning `INEFFECTIVE` message `subprogram "NAME" has no effect`
also requires its own declared procedure's exact name, positive declaration
location in `main.adb` or the selected package specification snapshot, and
absence of suppression, annotation or justification. It discharges no check.
The exact `INEFFECTIVE` unused-copy-back message additionally permits a bare target identifier and the
exact declared procedure callee in `"TARGET" is set by "PROCEDURE" but not used
after the call`. It supplies no initialization or safety evidence.

Identified local functions and procedures additionally permit `UNUSED_VARIABLE`
with exactly `unused variable "NAME"`, where NAME has the checked Ada identifier
shape and source-length bound. The new `INOUT_ONLY_READ` rule accepts only
`"NAME" is not modified, could be IN` for a procedure's `in out` formal;
`UNUSED_INITIAL_VALUE` accepts only `unused initial value of "NAME"` for a
procedure's `in` or `in out` formal, or a function's `in` formal. These two rules
require the exact declared formal spelling and eligible mode of the declared
local owner, never Main. They retain warning severity, flow provenance,
`main.adb`, positive location and absence of every suppression/justification
field. Columns and record order do not bind formals. Mutation tests exercise
these restrictions; the SPARK executable/ghost refinement shares the message
classifier and does not independently prove that its acceptance is narrow enough.

Package applications additionally audit the package root and all declared
routines under a separate source-derived scope. This includes the singleton
and every protected operation when present. The singleton owns component
initialization checks and each operation owns its body checks.
Procedure runtime effects allow
only the runtime operations resolved in that original unit; package input
acquisition and authored package postcondition claims remain excluded. Their
warning list permits the exact Image and `operator-reassociation` advisories
at the selected package body snapshot's `.adb` origin under their existing field
and provenance rules. Formal, termination and `out` initialization records
use the selected package specification snapshot. Ordinary body advisories use
the body snapshot. Safety records may use either snapshot at the original
coordinates. Main's optional package imports must name declared routines at
the specification origin.

The driver reads the author siblings using the full lowercase package name.
The private workspace holds one selected package and uses that lowercase name
as its physical stem through 64 ASCII bytes, inclusive. Longer names use
`pkg_unit` for their two snapshots and the indexed report `pkg_unit~1.spark`.
The GPR selects the full package unit name at index one. Both auditors use
full source-declared owner names, physical snapshot filenames and unchanged
source coordinates. The author sibling paths must be usable on the host.
The pinned tools require a stable workspace and sufficient capacity for full
paths and their own files.
[Package artifact ledger and assumptions](evidence/package-artifact-names-20261211/README.md#physical-package-components)

In the independent Python audit, when a package inventory is present, each
applicable proof, termination or `out` initialization witness for either Main
or the package must match a SARIF result in multiplicity and at the same rule,
message and location. SARIF must carry the exact physical snapshot URI,
integer coordinates, one logical location with the full source-declared
owner, and the `pass`/`none` classification. The native audit reads the
selected SPARK reports. The independent comparison relies on the pinned
producer to generate the complete obligation set.
[Evidence auditor](../scripts/check_evidence.py) · [Filename controls](../tests/test_library_packages.py)

Hidden-state unused-write messages require the exact procedure spelling from
the specification and a member of its source-derived transitive `May_Write` set.
Main uses lowercase qualified `package.state`; within the package the target is
the bare state name as declared in the body. Explicit-formal copy-back remains
a separate bare-target case. No allowed advisory substitutes for required
coverage, termination, initialization or safety evidence. Both auditors' package
regressions mutate those policy fields against retained reports and independent
source metadata; the native probe obtains metadata through the actual analyzer.

The Main warning list separately classifies the pinned `imprecise-image` advisory
(including only the producer's `Image`, `image` or `IMAGE` spelling) and the
exact `array-initialization` message `initialization of an array in FOR loop is
handled imprecisely [array-initialization]`. Both require their exact producer
state: warning severity, trivial provenance, `main.adb`, positive location,
unknown status, no entity or justification, empty suppression string and empty
proof tree, with the corresponding SARIF classification. These notes withhold
information and waive no check. Package bodies also permit the Image note with
the same exact producer/SARIF state and their physical body snapshot filename.
Array-initialization remains excluded from package reports.

Main and the selected package body additionally permit only the exact
`operator-reassociation` message `possible reassociation due to missing
parentheses [operator-reassociation]`. The origin is `main.adb` or the selected
package body snapshot's physical `.adb` filename, respectively.
It retains warning severity, trivial provenance, positive integer line and
column, unknown status, no `entity`, `justification`, `justified`, `annot_kind`
or `justif_msg` field, an empty suppression string and an empty proof tree.
The native field/projection policy and the evidence
auditor's exact producer field set, matching native/SARIF diagnostic multisets,
SARIF open/warning classification and producer-generated external marker remain
required as described [above](#audit-of-the-boundary).
This pinned-association advisory contributes no discharged check and permits
no authored suppression or justification. Other diagnostics remain rejected.

No-output sequences and static elimination can produce Main alone with or
without length/range/index/overflow/division checks or advisories. The checker retains
complete Main/local-subprogram coverage, all emitted check requirements and approved dependency references.
The external producer premise, rather than accepting arbitrary entity omissions,
justifies this finite set of report shapes. The Python evidence helper mirrors
the policy for genuine reports of the pinned producer and cross-checks SARIF
records and totals. This does not claim equivalence for fabricated or escaped-key
JSON; neither auditor's JSON handling changes for this repair.

Automatic completion relies on faithful and complete range, length, index, overflow
and nonzero-divisor obligation generation and the accepted entity/advisory/check shapes. Applicable static
elimination remains a frontend premise, but elimination of every satisfied
assignment length check is no longer required: emitted length checks need their
own semantic/discharge argument and successful solver records. Matching fields
alone cannot establish that no obligation was omitted. An unexpected genuine
shape or unproved check for admitted source is an implementation/toolchain
defect, not permission to weaken membership or suppress obligations. Native
binding discovery corroborates these classes. The [branch record](branches.md)
retains the earlier String/path evidence; the
[scalar/loop/Image delivery record](for-loops-integers.md) tracks the extended
schemas, implementation and source-correspondence validation.

Application proof uses `-U --mode=all --report=all --checks-as-errors=on --level=2
--prover=cvc5,z3,altergo --steps=100000 --timeout=0 --memlimit=1000 -j1
--no-loop-unrolling`. All output
routes use `--warnings=continue` to classify their exact permitted advisories
from complete reports; null retains `--warnings=error`. Unexpected audited
diagnostics prevent publication, and all selected library reports remain strict.
Successful tool termination and accepted content are separate requirements: a
warning can occur in `flow` with empty `warn_error`, including when
`--warnings=error` causes failing exit status. These checks do not claim that
the frontend emitted no compiler warnings.

The fixed library obligations are discharged on
every fresh application compile; application membership remains independent of
those results. Zero wall-clock timeout is not a guarantee against environmental
failure. Compiler development proofs have their separately documented cached,
wall-clock-limited configuration. The intermittent GNATprove JSON failure
seen in compiler audits has not been proved impossible for application runs.
Such a tool failure prevents publication and is reported as a defect, never as
nonmembership or successful verification. Prover step limits do not bound
frontend/flow work, operating-system delays or total elapsed time. The bounded
composition argument must establish the generated range, exact-length, index, overflow and
nonzero-divisor schemas for every permitted declaration, expression, assignment and
control-flow path, including scalar intermediate intervals, Integer Image length
and loop bounds, indexes and body composition. It does not prove that the bundled proof portfolio automatically
discharges every source schema accepted by Lean's endpoint-discharge checker.
Completion within the 100,000
normalized steps and 1,000 MiB per-prover-process memory cap, with sufficient
environmental resources, remains an explicit tool-contract premise. GNATprove
16.1 had already selected that cap for `--level=2 --memlimit=0`; the explicit
nonzero option preserves the effective policy and makes it testable. The pinned
Why3 runner enforces 1,048,576,000 bytes of address space per external prover on
Linux, not a bound on all concurrent proof processes or frontend/flow work.
GNATprove converts normalized steps to Why3 limits of 100,000 for Alt-Ergo,
3,515,000 for CVC5 and 80,450,000 for Z3. The
[policy repair record](proof-policy-repairs.md) records actual limits and the
64-leaf regression. The review found Alt-Ergo out of memory on an admitted goal;
Z3 proved every measured hard goal within the cap. No universal memory headroom
or success of every selected solver is established. The bound of
sixty-four leaves limits each expression to sixty-three concatenations. A separate
sixty-three-operator source budget includes initializers, predicate operands and all
body arms, allowing one maximal expression or that total spread across positions.
The [larger-expression record](larger-expressions.md) gives the composition and
capacity evidence and its limits. Proof cost can differ
by expression position. [Sequencing probes](statement-sequencing.md) produced
314,746-byte and 469,246-byte Main reports within the source/operator limits,
exceeding the previous application buffer. Retained application audit data now
has a 256 MiB domain; retained runtime data stays within 262,144 bytes. The
[capacity repair](report-capacity.md) derives their envelopes from current
source and producer fields. A streaming reader validates the complete JSON
and replaces only immediate `check_tree` values in flow/proof records, removing
the dependency on unbounded unsuccessful-solver reason text. Original evidence
stays unchanged. Faithful complete producer structure remains a tool premise;
the derivation is neither a solver-time bound nor a Lean JSON-size theorem.
The following measurements used the historical 2 MiB raw-report capacity.
The initial dense 800-assignment run was externally stopped
before report generation; the external review subsequently completed that static
case within the application report buffer. The subsequent 769-assignment
argument-input case also completed, using 94.6% of that buffer with 5.4% headroom.
Their measured translation cost and memory use, and an admitted but uncompiled
771-assignment variant, are recorded in the [sequencing record](statement-sequencing.md).
The later review of `4503d17` proved and built the 782-assignment specimen:
826 checks, a 2,013,253-byte Main report (96.0% of the buffer), and 83,899 bytes
(4.0%) remaining. The reviewer reported 33.6 minutes and 6.1 GiB while other
probes ran; the [branch record](branches.md#bounded-5bc-capacity-assessment--2026-10-14)
distinguishes the corroborated source/report from those reported measurements.
The [Names and Calls review specimen](names-and-calls.md#dense-assignment-review-evidence)
fits 785 assignments in 4092 bytes and proved 829 checks, with a 2,020,723-byte
Main report (96.4%) leaving 76,429 bytes. Its 32-minute timing is reviewer-reported.
The [Larger Expressions dense probe](larger-expressions.md#dense-composition-and-report-capacity)
combines 758 assignments and 63 concatenations in 4096 bytes. All 865 checks
proved in 53.6 minutes, with 8.71 GiB sampled aggregate RSS. Its 2,065,005-byte
Main report left 32,147 bytes (1.5%) of the historical 2 MiB buffer. A separate
runner applied the production report policies; full code generation and expected
Reject executions passed. Review B1 found a denser static-shell construction
leaving only 0.28–0.29%, with timing-dependent credits able to exceed that margin.
The [capacity correction](review-343c2f8-repairs.md#report-capacity-correction)
records the deterministic floor and measured contribution; the specimen does not
justify whole-language report capacity.
None of these cases establishes a universal worst-case bound. An interrupted
experiment establishes neither solver failure nor measured capacity. No statement/output-count
restriction is inferred from those interruptions.
Native boundary experiments
corroborate the argument; they do not establish a completeness premise for
arbitrary SPARK. See the [assurance argument](assurance.md) for the checkpoint's
current proof status and exact theorem boundaries.

The driver's proved contracts require source membership, exact source/project
write observations, matching source reads, the accepted report predicate, and
successful calls of the specified proof/build commands before publishing or
running an artifact. The corresponding external file and process effects rely
on the approved runtime/tool semantics. The conditional Lean toolchain theorem
and its exact scope are described in [the assurance argument](assurance.md);
these contracts do not constitute verification of libc or GNAT itself.

## Source correspondence and semantic assumptions

For the delivered bounded-package checkpoint, `ApplicationPackageOriginalSourceAssurance`
is the three-original-unit endpoint. The reviewed version was conditional on a joint
`Actual.Imports` interpretation and used model slots for several Silver-owned
wrapper callees. The [external-review repair](reviews/review-f6b7e22223/README.md)
adds the shared reader consistency construction and explicit native callee
composition, and binds source-only tool operations to original source readings.
These project-owned correspondence obligations passed the
[November 30 complete source and Lean checkpoint](evidence/bounded-library-packages-416-20261129/external-review-validation/lean-source-complete/README.md).
The earlier pause on proof execution was superseded by the owner's validation
instruction. The existing frontend, generator, solver and executable-preservation
premises remain separate from those checked obligations.

For scalar calls in expressions, `SourceLibraries` and the worker-backed outer
callee construction retain one family of physical Integer, condition and
user-call workers. The derived `CurrentTools.Context` holds `Imports` and the
static Boolean library. The source-library constructor interprets the selected
Ada bodies and the return contracts on the native
argument domain, including machine-bounded flow intervals and typed package
metadata. `CurrentTools.model_tool_contract` constructs the modeled tool
operations for each context supplied to it. The existence of the reader
interpretation over the full native domain is a separate frontend and
verified-contract premise. [Physical reader review and response](reviews/review-scalar-physical-library-20261202/README.md)

The current expression-call language assembles its worker-backed single-file
and packed endpoints in `ScalarExpressionSourceEndpoints`, with
`ScalarExpressionCurrentSourceEndpoints` specializing the source gates to the
actual compiler in `Silver.ScalarFunctions.Initializers.CurrentSource`.
`CurrentSource.Correspondence` contains the predicate source checks and worker
scanner interpretation. The `selected` and `single` theorems additionally return
`CurrentSource.SingleSourceChecks`. Its five closed checks cover the
Output_Profile selector body (`Single.Checked`), specification
(`Single.SpecChecked`), routine metadata selectors (`Single.MetadataChecked`),
profile source bridge (`Silver.SourceBridge.CheckedSource`) and native scalar
specification (`Silver.Integer.NativeSourceChecks.CheckedSource`). The packed theorem returns
`ApplicationPackageSourceBridge.Actual.CheckedSource`, including the current
package completion, Main, statement and call gates. The repaired
checkpoint checked the combined source interpretation and the equivalence
between ordered and frozen output initialization at the body-entry runtime.
[Delivery evidence](evidence/scalar-expression-calls-444-20261130/gemini-response/README.md)

The
[scanner-composition repair](reviews/review-scalar-endpoints-20261202/README.md)
and [final review response](reviews/review-scalar-final-proof-20261203/README.md)
retain the focused scopes and repairs.

The retained `ApplicationPackageOriginalSourceAssurance` and
`ApplicationPackageModelImports` modules now expose their conditional pipeline
in `ApplicationPackageOriginal.Model`. Supplied `Imports` provides the completion
and Main libraries and reader identities used by that model. Its shared wrapper
and declaration source checks do not identify those libraries with the current
physical package scanner. The historical bounded-package checkpoint and this
conditional model therefore supply no substitute for the current packed source
and execution connection. Neither endpoint family removes the physical worker
execution/native-contract or external-tool premises described above.

Handwritten modules fix the source bindings for the actual recognizer
specifications/bodies, lexical and context/name helpers, bounded and scalar
integer literals, scalar expressions, length intervals, path facts, Image theory,
scanner, templates and file transformation, the six common library files
and the three additional input files. The `Silver.AuthoritativeSource` facade imports
all bindings; each certificate imports only its own binding. The certificate
generator emits candidate reconstruction data and cannot select replacement bindings. Lean
checks that every source byte, including comments and literals, belongs to
HT/LF/CR or printable ASCII. A checked-in complete token shape fixes declarations,
scopes, aspects and bodies, rejecting inserted operators/helpers, renamings, and
alternate literal spellings outside that reviewed shape.

The output bridge's complete source shape includes both lexical helper units.
Moved ghost expression and header checks refer to the helper specification;
ordinary helper-body checks refer to its implementation. The helper imports
`Silver_Profile` lexical primitives, and the bridge checks equality of its source
bound and comment introducer with the output profile. Composed expressions, predicate/body scanners and shell recognition remain in
the output recognizer; bounded numeral and path arithmetic live in their checked
helper units. `Silver_Names` reads context clauses and resolves only the existing
packages and operations. Its unchanged lexical callees retain their established
meanings; checked expression trees and recursive uniqueness establish the new
helpers, while native proof connects executable loops to their contracts.
The composed checked-source record also proves `Names.fixedAt = Compose.fixedAt`
and `Names.take = Compose.fixedAfter`. These checked identities detect divergence
between duplicated helpers; they do not remove the lexical-callee interpretation
premise or derive arbitrary Names call records from source.

One unchanged lexical callee is `Silver_Output_Lexical.Valid_Name_State`.
The array-binding `Primitives.validNameState` law interprets its result as
`(first = 0 ∧ after = 0) ∨ NameSpan text first after`, for valid source text and
the complete cursor domain `first, after ≤ 4097`. This agrees with the Ada
expression function, but its denotation is an interpretation premise rather
than a separately source-derived typed-tree result. The law supplies side
equivalences for named-table validity predicates. Separately,
`PredicatesCorrect.validType` is consumed by the callable-frame equations. The
[focused review and response](reviews/review-pr412-claude-response-20261122.md#focused-proof-dispositions)
record this scope without changing the existing frontend boundary.

Named associations select the actual library formal (`Item` or `Default`); no
author-source rewriting is involved. Resolving these reviewed package
imports and declarations retains the existing Ada/GNAT interpretation premise;
the helper remains Silver-owned SPARK subject to complete native verification.

`SourceBridge.CheckedSource` combines the byte, token, declaration, expression,
catalogue and refinement checks. The recursive expression interpretation is
parameterized by its callees. Applying the recursive uniqueness lemmas connects
every interpretation satisfying the checked definition equations to membership.
The [review repair](common-expressions.md#external-review-of-9b72d36) supplied
the composed witness missing at `9b72d36`. Its helper equations remain reusable;
the obsolete fixed-shell equations are separate from the new scanner. The current
predicate interpretation combines independent concrete models for the integer,
path, condition, basic statement, recursive body and outer-shell equations.
`PredicateSourceChecks` carries the current source gates.
`PredicateSourceBridge` and `PredicateCorrespondence` retain conditional
recognition and report-selector conclusions for their stated older model
equations; current source gates do not supply those equations. The admitted
scalar-call language uses `ScalarExpressionCurrentSourceEndpoints` and its
physical single-file and packed-package scanner connections. The native models inhabit their range/progress
contracts as well as the raw equations. This establishes interface consistency;
arbitrary-callee correspondence still has the Ada/frontend interpretation premise
below. These equations are semantic interfaces, not project axioms or an
assumption that membership implies proof success.

For bounded mutable Integer objects, the native `Body_Environment` contract
preserves the active count and maps each fixed-array slot through `Body_Binding`.
GNATprove discharges that owned contract for the iterated array aggregate. The
typed binding update and full-array contract derive the active-prefix mapping used by the predicate
adapter: mutable bindings use declared ranges, while immutable snapshots and
name/staticness metadata are preserved. Interpreting the checked native
postcondition and record fields uses the existing Ada/frontend premise. The
mapping and its evaluator connection are proved, rather than assuming that an
arbitrary environment transform equals the model. The
[capability record](bounded-mutable-integers.md) tracks the extension's complete
source and native validation separately from its focused model checks.

In the `Form_Result` evaluator, normalization is interpreted as identity and
source-length/allowed-character checks use their specified meanings directly.
The renderer checks the native calls, but their denotations at this site remain
part of the frontend interpretation premise rather than being routed through
arbitrary lexical-callee projections. Concrete witnesses establish consistency
of those meanings; they do not verify the physical Ada frontend.

Lean functions are total even outside the checked native domains. Their
out-of-domain totalizations are modeling artifacts, not equivalence claims for
arbitrary Ada executions. The interpretation preserves actual values inside the
native domains. Source contracts, machine types and GNATprove establish that
every executed helper call stays inside them. Neither a concrete witness nor a
totalized value replaces those domain obligations.

The remaining interpretation premise is that approved Ada/GNAT frontend
semantics gives this fixed fragment its modeled predefined operators, indexing,
evaluation and machine bounds. For the runtime it also supplies statement
sequencing, conditional branches, element-order String iteration, local constant
initialization, early returns, predefined C integer comparisons, and Static
ghost erasure. The IO bridge
allows only fixed ghost actions and loop annotations and checks their Static
declarations plus the numeric output bound; it does not type-check arbitrary
Ada statements. The argument bridge renders its entire owned body without
ghost-erasure slots and checks the pure query contracts and existing GNAT import
signatures. The predicate language proof connects shared expressions and declarations
to ordered statements, short-circuit conditions, recursive choices, path-sensitive
fixed-bound preservation and cumulative returning-call effects. Its source bridge
checks actual helper and scanner bodies, token sequences, identifier roles and
acceptance/report selectors against those models. The retained `OutputSourceBridge`, `NamedSourceBridge`,
`ArgumentsSourceBridge` and `LexicalSourceBridge` supply lexical/runtime
correspondence; obsolete fixed-production suffix claims are removed when their
Ada functions are replaced. The preceding Compose String Results Linux checkpoint
validated that composition bridge and its whole-project axiom/module coverage.
The completed Copy String Values checkpoint validates that earlier bridge and
constant-read derivations with a fresh whole-project axiom/coverage audit. The
shared-binding source replaces slot-specific reads with ordered declaration and
store relations; its source interpretation and complete checkpoint passed, as
recorded in [the capability record](shared-bindings.md).

Ada interpretation supplies predefined String equality/concatenation, assignment
and the conditionally executed control flow. Source operand order determines
concatenated byte order without asserting an Ada operand evaluation order.
Literal decoding and case-insensitive binding remain exact. The argument runtime
models byte values and its SPARK contract establishes canonical lower bounds;
path-justified fixed-length assignment and conservative branch joins preserve
initialized bounds. A separate model or matching token-shape pin alone does not
establish correspondence with the actual recognizer.

The [validated bounded String and Character increment](bounded-string-characters.md#delivery-assurance-and-validation)
retains this frontend boundary for predefined
Character ordering, String indexing and slicing, concatenation bounds, and
assignment sliding. It adds no runtime library or external dependency. Its
source-derived bounds argument preserves noncanonical and null intervals:
valid null bounds may differ from metadata while denoting the same empty
sequence; nonempty indexed or sliced prefixes require equal actual bounds.
The implementation keeps Character values distinct from one-byte Strings and
checks the exact native helper domains, bodies, precedence and identifier scope.
These checked correspondences and complete native proof remain required;
neither the frontend premise nor finite examples replace them.

GNATprove establishes normalization, bounds and
the executable `Accepts = Is_Member` refinement. The combined argument does not
claim a verified arbitrary Ada parser, complete name-resolution semantics, or a
single theorem for the entire compiler, shell and operating system. The
[assurance argument](assurance.md) states the precise theorem boundaries.

## Versions and platform scope

Build state is isolated by native OS and architecture: `linux-aarch64`,
`linux-x86_64`, `macos-aarch64`, or `macos-x86_64`. `.tools/<host>/` owns the
Alire and Lean installations and Alire settings, cache, and toolchains.
`.silver/<host>/` owns the Alire manifest copy and lock, generated SPARK
configuration, compiler objects and executable, proof workspaces and evidence,
and unique user-program directories. No shared current-host selector is used.
Legacy unkeyed artifacts are retained but unused; authenticated release archives
may be copied from the legacy cache without modifying them.

`scripts/dev.py` selects the native host before invoking development tools.
`silver.gpr` requires an explicit supported `SILVER_HOST` and has no usable
default. The actual SPARK compiler uses installation-anchored `Silver_Build`
configuration and accepts invocation from any working directory. Relative input
paths are resolved in the caller's directory; artifacts and tools use the
configured absolute installation root. Its workspace contract checks that fixed
prefix and the six-character alphanumeric suffix returned by `mkdtemp`.
Bootstrap quotes installation paths and checks the compiler's path/command
length bounds. Moving the checkout requires bootstrap and rebuild. Admission
and compilation remain in SPARK.

Alire loads settings before processing its directory/configuration switches.
All invocations therefore start in the isolated context with
`ALIRE_SETTINGS_DIR` pinned. `ALR_CONFIG`, `GPR_CONFIG`, `GPR_PROJECT_PATH`,
`GPR_PROJECT_PATH_FILE`, and `ADA_PROJECT_PATH` are removed from both development
and runtime invocations before Alire starts. The generated shell prefix uses
absolute quoted paths for the context, settings and Alire executable; the
compiler process itself retains the caller's working directory. These controls
are not full hermeticity: native environment and toolchain integrity remain
external assumptions.

The Lean proof tree is private to the host and reads the authoritative `src/`
through a checked link. The generated source-certificate modules, Lake artifacts
and manifests are written there; the final audit records the actual imported
scope for its exact inputs. Shared proof inputs are fingerprinted
and must remain unchanged throughout a run; tools and protected workspace
copies are also checked for stability. Routine evidence contains an aggregate
input digest, scope, modules, tool version and identities, timings and replay
status alongside the log. `--provenance` adds detailed input, workspace and artifact
inventories. The imported module inventory and transitive axiom audit come from
a fresh execution after every build, including cache hits. With no target, the
audit requires every project module. `--target` checks only the selected actual
import closure and writes separate partial evidence, not a complete
source-correspondence result.

Ordinary proof files use Lean's module system with their current computational
interfaces exposed. The complete audit, reusable audit helper and generated
focused audit driver deliberately retain legacy imports, which load transitive
private declarations. This preserves checks of unused private assumptions behind
ordinary module boundaries. A top-facade `import all` in a module audit alone
does not supply that coverage. The [migration record](lean-modules.md) documents
native proof-reuse, source-invalidation and private-axiom controls.

Local cached Lean objects rely on Lake's dependency tracking and the pinned
Lean toolchain; routine runs do not independently recheck imported objects.
The runner rejects direct `skipKernelTC`, `addDeclWithoutChecking` and
`addDeclCore` references in project proof sources/configuration and generated
candidates, except the audit's exact read-only option guard. It also checks
retained Lake traces for unsafe build arguments before reuse and after every
phase. Those traces retain weak arguments even when configuration is reverted.
Missing traces require Lake's normal rebuild. Source/configuration review and
honest local cache records remain assumptions: this policy is not a sandbox
for hostile metaprograms or forged artifacts.
`--replay` (also `--full`) adds a fresh independent whole-project kernel recheck
for toolchain/cache investigations or explicit audits. It cannot be combined
with `--target`. `--clean` discards the local proof workspace without implying
replay. The Oracle requires complete proofs and correspondence, not this
additional standalone recheck. Each embedded Ada source file is a binary input
dependency of its own handwritten binding
module, rehashed on each invocation. Changing one file invalidates that binding,
its certificate and transitive importers. Unrelated certificates and models can
remain cached; changes to their shared Lean dependencies still invalidate them.
Exact one-module libraries follow the umbrella library in the handwritten Lake
configuration so the pinned Lake version selects their specific ownership.
This cache boundary retains complete default audit coverage and optional replay.
Lean/Lake startup receives explicit native tool, sysroot, configuration, and cache paths;
inherited Lean/Elan search
paths and tool selections cannot redirect it. Artifact restoration is disabled
for proof checking; this does not disable the local Lake build cache.

The handwritten import facade is protected like other proof inputs; only the
candidate modules enumerated in [the Lean runner](../scripts/check_lean.py) may
be regenerated. After generation and
again after checking, noncandidate workspace modules and
project/toolchain files must equal the captured shared bytes. Files and their
workspace parents may not be symlinks. A candidate generator therefore cannot
replace a handwritten binding or proof module while leaving only a self-consistent
workspace hash; candidate reconstruction remains separately checked by Lean.

Alire 2.1.1 and Lean 4.34.1 downloads have pinned upstream SHA256 hashes for Linux
and macOS on ARM64 and x86-64. Alire checks the indexed binary origins for GNAT
16.1, GNATprove 16.1, and GPRbuild 26.0. The approved patch-level variation does
not remove the requirement to verify the implementation on each platform.

Earlier Linux ARM64 implementation and workflow validation is retained in
[the repair record](review-repairs.md) and [the workflow record](proof-workflow.md).
The external native macOS ARM64 review of Hello World commit `3fdda42` passed
warm and cold compiler audits, tests, Lean replay, axiom audit, fresh kernel
recheck and application execution; its actual scope is recorded in
[the Hello World record](hello-world.md). That evidence covers the reviewed
baseline, not subsequent repairs or the named-string and argument capabilities.
Their original Linux evidence is recorded in
[the follow-up repair record](hello-review-repairs.md),
[named strings](named-strings.md) and [command-line messages](command-line.md).
The subsequent independent macOS ARM64 review validates command-line commit
`e14ba1a`, including its compiler audit, full test suite, Lean replay and fresh
kernel recheck. That retained evidence does not validate later changes.
The [command-line review repairs](command-line-review-repairs.md) record this
baseline and the follow-up validation scope. The newer concatenation increment's
validation belongs in [greeting.md](greeting.md). Its independent native macOS
ARM64 review validates implementation commit `a73f85e`; the retained inputs,
reports and Lean artifacts were corroborated read-only on Linux. This is a
full audit/replay with cache reuse, not a cold GNATprove or clean Lean run.
Those historical records do not cover x86-64 execution. A later
[external review](command-line-greeting.md#external-review-disposition) reports
native macOS validation of the guarded form and all-core Lean defaults. That
attributed report is distinct from the retained historical artifacts; its raw
records are unavailable here, and obtaining or corroborating them is entirely
optional. The owner has disabled
GitHub Actions repository-wide and directed local validation. The retained
[workflow](../.github/workflows/verify.yml) for `ubuntu-24.04`, `ubuntu-24.04-arm`,
`macos-15-intel`, and `macos-15` (ARM64) is dormant. Hosted results are not a
required follow-up. See [host readiness](host-readiness.md) for current native
validation, historical hosted activity and recovery of the old hosts' evidence
and caches. Under the
Oracle, Linux is primary and native macOS validation is independent and does not
block completion of the Linux milestone. Historical checkpoint files describe
their dated baseline, not the current validation state.

## 2026-11-05 Image advisory casing correction

The pinned producer renders the Image attribute name as `Image`, `image` or
`IMAGE` according to the defining unit's casing. The native and Python Main
report policies accept those three exact complete messages; the rule, location,
severity, provenance and all other structural checks are unchanged. No safety
check is waived. Each alternative has the same byte length, so the existing
report-capacity bounds are unchanged. The
[interim response](interim-review-response-20261105.md) records the repair and
its completed repaired Linux native and Lean/source validation, including actual
input, installation-path and cache scopes. The
[closing delivery review](reviews/review-interim-response-closing-20261105.md)
passed.
