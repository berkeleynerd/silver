# Current physical package completion and unit comparison — 2026-12-11

This bounded #510 lane is implementing the Current physical package-unit
comparison authorized through the parent operations thread. It does not close
#510, #417, or draft PR #513 and does not claim complete feature assurance.

Editor: `tmp/protected-physical-unit-510`, branch
`proof/protected-physical-unit-510`, initially `160e77e41a`. Validator:
`tmp/protected-physical-unit-check-510`, branch
`validate/protected-physical-unit-510`. Owned implementation files are
`ProtectedPhysicalUnitDomains.lean`, `ProtectedPhysicalCompletion.lean`,
`ProtectedPhysicalUnit.lean`, and the public `ScalarWorkerPackageUnit.lean`
facade. No Ada source is changed. The selected policy is Astra Max; actual
runtime model/effort and token/cost telemetry are unavailable. Harness goal was
null; CLI memory was unavailable and has not been updated.

## Contract and implementation direction

The public goal is exact equality of the installed Current physical unit with
`ProtectedObjects.PackageReaders.readUnit`, using the same source, Boolean
reader, ordinary callbacks, initializer cells, and actual `storage.unit`.
Premises are the actual Current `Specification.readPackage` result, accepted
exports, `sources.Valid`, and the native state-valid guard. Final accepted unit,
complete metadata, accepted application, and valid process arguments are not
premises. Every partially written metadata result on rejection must agree.

The local completion domain contains only structural source/frame facts:
`ReaderFrame`, metadata typing, closed tables, state-frame layout, ordered state
source names, nonempty declared bounds, the actual source lower bound,
and the already-completed functions' empty write masks. Source names use the Current
`OrdinaryState.StateNames`, permitting protected and ordinary declarations to
share spelling while retaining distinct source identities. It is distinct from
the semantic `PrefixFacts` certificate. Current completion-domain and table
lemmas preserve these fields before the next callback, even if a later step
rejects. Component declared bounds are derived directly from the original
accepted component initializer calls, rather than a final metadata guard.

The physical completion draft preserves protected getter output assignments,
ordinary scalar output assignments, direct-callee and acquisition fields, the
full recursive scanner, actual action/ordinary effect modes, return checks,
and exact metadata installation. Drafts are not checked results.

The checked sibling Current scope helper was imported as `cf43ddd4b8`
(original `c796c7d086`); its source-specific accepted-export contract requires no
metadata typing or accepted final body. Its own validation remains recorded
by the specification lane.

## Validation setup and first diagnostic

Managed status was read before validation. The initial focused check uses
Linux x86-64, guest CPU 3 through `taskset`, one Lake worker, one Lean process
thread, and 8192 MiB per-process threshold. The resource reason is
`host's eight-CPU allocation; assigned Current unit comparison lane`.
The two operation validators named in the task brief were not mutated.

Cache reuse came from the quiescent initializer validator's successful
`20261211T223933-7279541a2597`. Sources, all native inputs, generator/tooling,
pinned tools and complete imported dependency closures were compared before
copying 1924 modules / 30775 artifacts (2123489385 bytes). Every copied artifact
was hashed before and after copying. Receipt:
`tmp/protected-coordination-417/510-physical-unit-cache.json`. A fresh recipient
audit remains mandatory; copied artifacts are not a new audit.

The first focused domain run's retained log is
`.silver/linux-x86_64/physical-unit-domains-01.log` in the validator. It entered
an unnecessarily broad legacy packed-helper dependency cone and exposed known
stale `completeMetadata` projections and the expanded `Control.Backing` default.
Those shared files are parent-owned; no repair was made in this lane.

The independent complete helper
`ApplicationPackageDeclarationsObjectSourceCandidate.lean:131:6` then failed
kernel checking at the explicit 8192 MiB threshold after 223 seconds. The
failure was excessive memory consumption, not a source equality counterexample.
Successful independent objects and the frozen run were preserved. The next
focused structural-domain check removes unnecessary old packed-helper imports;
source-helper retry or donor reuse is coordinated with the parent before the
physical-completion check. No source, heartbeat, recursion, contract, or domain
was weakened.

## Checked structural domain

The specification lane temporarily loaned its released validator and guest CPU
2 for two small focused checks, preserving the productive original CPU 3 run.
The first, `20261211T232733-06bed7ab295e`, reported only local elaboration
issues: a missing namespace open, explicit local-result rewrites, and an
unfold before the interval arithmetic check. The corrected check
`20261211T232853-144748483252` passed `Silver.ProtectedPhysicalUnitDomains`
and a fresh audit of 118449 declarations with only `propext`,
`Classical.choice`, and `Quot.sound`. Build elapsed 8.933 seconds; audit elapsed
5.497 seconds. It used one worker/thread and 8192 MiB on CPU 2. The loaned
validator was released immediately afterward.

The checked domain file SHA256 is
`1f9f4f6562ffba667b318521e8b08649d48406a535f9a33d0020f31a79269266`.
Its exact retained [log](protected-physical-unit-510-20261211/lean-focused.log.gz)
and [evidence](protected-physical-unit-510-20261211/lean-focused-evidence.json.gz)
cover header construction, current completion advancement and write-mask
preservation, and component-bound derivation from original initializer calls.
They do not yet check the physical completion comparison, the unit-entry
extensions being assembled, or the public unit facade. The shared dependency
repairs and the sibling's all-path completed-count preservation have been
imported separately; no new shared helper was edited in this lane.

## Current entry and shell assembly

The parent assigned guest CPU 7 for an isolated model validator,
`tmp/protected-unit-model-check-510`, while the original CPU 3 source run stays
frozen. The initial model cache copied 1582 complete matching audited families
from `20261211T232853-144748483252`, excluding active families and the changed
domain file. All common native/tooling inputs and copied artifacts were checked;
the receipt is `tmp/protected-coordination-417/510-unit-model-cache.json`.

The entry extension derives both public and private frames directly from the
Current specification history. It retains distinct defining spans when public,
private and ordinary declarations share spelling. The ordinary object pass
extends the same domain. A first focused extension check found only missing
namespace opens and syntax errors. Its corrected follow-up,
`20261211T233949-b47e97571828`, reduced the domain failure to one redundant
`rfl` after an already-completed rewrite; that tactic was removed. The independent
native-unit model dependencies completed and were retained. These failed runs
are not reported as audited entry success.

The structural shell proof is split from the packed physical completion proof.
`ProtectedPhysicalUnit.equal_of_completions` replays the original protected pass,
ordinary object/routine loops and footer, preserving complete native locals on
rejected paths. Its callback-equality premise quantifies over the complete
derived prefix domain. The public `ScalarWorkerPackageUnit` facade discharges
that premise with `ProtectedPhysicalCompletion.equal`; its public premises
still require no accepted final body or final metadata guard. Both remain
drafts until the focused checks pass.

The parent-owned import-only `PackedContext` change removes the unrelated whole
object-source dependency, retaining actual static-reader source correspondence.
With explicit parent coordination, the quiescent CPU 7 validator reused only
the completed `StaticBooleanActualSource` closure from frozen source run
`20261211T213332-9360903832fe`: 208 matching source modules, 13 missing compiled
families and 208 artifacts, all common inputs and before/after hashes checked.
Active and failed families were excluded. Receipt:
`tmp/protected-coordination-417/510-unit-static-boolean-source-cache.json`.
The donor aggregate is failed/pending and supplies no assurance claim. A fresh
recipient build and declaration audit remains required.

After that transfer, the parent authorized retirement of the superseded CPU 3
run if its remaining work matched the retained objects. The comparison checked
the complete 13-module closure of all eight output-line modules, all common
native/tooling inputs and 128 retained artifacts; every hash matched. The
retirement receipt is
`tmp/protected-coordination-417/510-unit-original-retirement.json`.
The original process group received one `SIGINT` and its command exited 130.
Its failures, captured inputs and independent successful objects were preserved;
the aggregate remains failed/interrupted. CPU 3 was released. The CPU 7 focused
comparison stayed active and its extended domain module compiled successfully;
its first structural-shell attempt found namespace/type ambiguity and an explicit
result-rewrite issue, being repaired in the separate editor.

## Narrow shell diagnostic and continuation

The corrected entry domain compiled again in the temporary CPU 3 narrow check,
`20261211T234753-984c33b20bc1`; the shell failed. Its errors were unresolved
structural lets in rewrite targets, incomplete typed-local-store simplification,
and concrete callback normalization at two reflexive goals. The complete log is
retained as `physical-unit-shell-07.log` and in the managed run record. This is
not an audited success. CPU 3 was released after collecting exit status 1 and
loaned to the parent's specification-source model check; that validator remains
outside this lane's edit scope while the parent uses it.

The next focused repair abstracts the completion-reader induction, explicitly
reduces structural lets, and keeps large callback definitions opaque where
only their equality is needed. The theorem domain, exact local-store result,
heartbeat limit and recursion limit are unchanged. CPU 7 continues the frozen
physical-completion dependency build; its independent successful objects are
preserved. The next check uses that lane only after the active build completes.
The harness goal was rechecked and remains null. Selected policy remains Astra
Max; actual model/effort and cost telemetry are unavailable.

The next shell check, `20261211T235444-57f920b39f97`, checked the abstract
completion induction but failed the still-concrete suffix theorem at the
8192 MiB kernel threshold; header reflexivity still reached the standard
200000-heartbeat limit. The recorded diagnostic therefore changes proof
structure before another run: abstract `UnitCalls` lemmas now carry header,
object/routine local-store, and suffix congruence. Concrete physical callbacks
are supplied only when instantiating those complete contracts. No resource,
domain or source guarantee was weakened. The retained
[run log](protected-physical-unit-510-20261211/physical-unit-shell-08.log.gz)
and next-input hashes identify the failed and repaired scope.

CPU 7's frozen `20261211T234307-0db5d207d211` finished with shared-helper
failures before reaching the physical completion module. It successfully built
the static Boolean candidate and actual-source helper, and the full scanner
dependencies. The parent supplied metadata-repair commit `2cd443706e`, imported
locally as `49a22e2258`; its separate focused audit was still running at import.
The old global-object attribute failure was already repaired by the sibling's
imported commit. The physical helper check now selects only the complete
`ProtectedPhysicalCompletion` contract and its dependencies on CPU 7. The
abstract shell is checked separately on the parent's reassigned CPU 3. Both
use one worker/thread and 8192 MiB, with unchanged heartbeat/recursion settings.
The public physical-read lane requested exports of `locals_equal`,
`outputs_equal`, and `scan_and_return`; these visibility changes preserve each
complete contract and are included in the next focused physical check.

## Continuation after operations monitoring recovery

The source-independent shell run `20261212T000710-8e72808ac736` and physical
run `20261212T000711-99f462989528` both failed. The shell retained its header
normalization failure; the physical helper had no remaining type mismatch but
still timed out while normalizing getter/input and composition terms. The next
prepared tool call was aborted before starting a check. On resumption, managed
status and live processes confirmed that neither validator was running, and
neither proposed next log existed. The same owner resumed the two assigned
lanes without a duplicate run.

The parent metadata consumer/evidence commit `95f756b7b4` was imported as
`cd81d4cad4`. Its evidence document was absent in this branch, so the incoming
document was retained when resolving the cherry-pick. Running validators were
left frozen. The parent confirmed that its packed application endpoint already
discharges `ConditionAgreement` using the proved `observed_condition`; the
selected-reader helper's explicit premise adds no trusted endpoint assumption.

Shell run `20261212T010246-c9f7df394eaa` exposed two bounded declaration-helper
elaboration repairs and kernel memory failures in the concrete suffix and
public shell. The next diagnostic therefore separates complete generic
declaration/native-step/suffix-callback/body congruence contracts from their
concrete `Prefix` and physical-callback instantiation. The CPU 3 helper input
ends before `suffix_equal`, with valid namespace closure and no unfinished
proofs. CPU 7 independently checks the complete local/input/getter helper
prefix, ending before `output_equal`. Full and selected-input SHA256 values
are recorded beside the logs. These checks do not establish complete shell or
completion success. Both retain the standard heartbeat/recursion limits,
one assigned worker/thread, and 8192 MiB. The full drafts remain in the editor.

The first helper-prefix checks (`physical-unit-helpers-17` and
`physical-getter-helpers-18`) failed without a fresh audit. The shell reported a
reserved `scoped` binder and a multiline header-value parse; both are corrected.
The getter's standalone `reference_input` helper elaborated, but using it in
the getter proof still exceeded the default normalization heartbeat limit. The
next focused input explicitly equates the selected grammar's `read` projection
with `NativeInput.readAt` before applying the reference-input theorem. This
tests the remaining conversion without unfolding the dense reached readers.
Checks 19 and 20 retain the same complete helper-prefix scope and resource
limits. Prior logs, prefix inputs and their hashes are retained in this evidence
directory. CPU 3's parent-owned specification-source model files remain intact.

Both repaired helper-prefix checks passed their fresh audits. Shell helper run
`20261212T011830-35d4fd0c5814` covered 123780 declarations; local/getter helper
run `20261212T011828-7864e8c8a39c` covered 215310 declarations. Each audit used
only `propext`, `Classical.choice` and `Quot.sound`. The shell helper build took
7.4 seconds; the explicit grammar conversion resolved the getter timeout.
Both checks include the complete extended `ProtectedPhysicalUnitDomains`
module: ordinary object extension, original Current specification entry, and
protected inner-frame domains. The prefix modules do not establish the full
shell or completion comparison. Their exact prefix source, full-draft hash,
validator input hashes, logs and audit receipts are retained under
`physical-unit-helpers-19` and `physical-getter-helpers-20`. These are native
Linux checks with unchanged one-worker/thread, 8192 MiB settings.

The full completion check `20261212T012041-510584563d73` failed at the
`scan_and_return` call inside the final ordinary composition: Lean could not
infer `length`, `reader` and `cells` from the intermediate `have`. All reported
errors concern this one call; no normalization or memory-limit failure was
reported. The next input supplies those existing parameters explicitly. Its
failed log, exact full input and managed run record are retained as
`physical-completion-22`. Full comparison and its fresh audit remain pending.

Full shell run `20261212T012041-e5d5d0c9fa83` still exceeded 8192 MiB while
kernel-checking the concrete `suffix_equal` and `equal_of_completions`
theorems. It also exposed an unreduced header let before an introduced running
hypothesis. The checked generic helper contracts remain valid. The next
diagnostic removes equality transport through the concrete `UnitCalls` record:
the already-proved primitive congruence is given its definitionally equal
target type directly. A complete suffix-only prefix, ending before the public
shell theorem, checks this hypothesis before another full shell attempt. The
failed full input and log are retained as `physical-unit-shell-21`; limits and
the theorem domains are unchanged.

The complete suffix diagnostic 24 still reached the kernel memory threshold,
so removing the record rewrite did not resolve the concrete conversion.
The next input isolates each concrete primitive/object/routine callback contract
as a complete helper before composing the suffix. Completion run
`20261212T012509-0b44035e666e` also reached the kernel threshold, specifically
in `ordinary_equal`, after the explicit-argument repair. Its next input moves
the generic ordinary-stage and checked-return congruence into independent
complete contracts, leaving physical-reader instantiation separate. Logs and
exact failed inputs for both are retained. No higher limit or narrower domain
is used. The editor has also imported the parent's checked Current Main/source
commits as `0f538d14f9`, `f25c981357`, and `4ec22342a2`; subsequent checks will
capture those updated dependency inputs.

The isolated callback check `20261212T013218-d292dd0331ff` identified only
`current_primitives` as the kernel-memory failure. Its object comparison and
object/routine domain-advance helpers reported no errors. The next focused
input proves record substitution at the `UnitCalls` level, then passes that
equality through an abstract `primitive_substitution` theorem. This keeps the
native header/footer comparison behind an opaque proved interface rather than
requiring concrete record conversion inside the native-step expressions.
This is a proof-structure diagnostic; the physical callbacks, theorem premises
and resource limits remain the same.

## Checked physical stage API increment

Run `20261212T013218-8ae4a9d158f9` passed the complete finite helper prefix and
a fresh audit of 215325 declarations using only `propext`, `Classical.choice`
and `Quot.sound`, on the updated Current Main dependencies. This increment
exports `PackageCompletion.locals_equal`, `outputs_equal`, `current_entry`,
and `scan_and_return`. It also checks the private generic ordinary-stage and
checked-return congruence helpers. The committed module ends before
`ordinary_equal`; it does not provide `PackageCompletion.equal`, the package
unit comparison, or its facade. The parent explicitly authorized this partial
API delivery for its independent PhysicalReads consumer.

The exact checked module hash and API scope are in
`physical-stage-helpers-25-api.json`; its source, complete validator input
hashes, log and audit receipt are retained beside that file. The uncommitted
full continuation is preserved in
`tmp/protected-coordination-417/510-physical-completion-full-after-stage25.lean`
and restored in the editor after committing the checked prefix. Build elapsed
464.229 seconds including updated dependencies; fresh audit elapsed 8.943
seconds. This is native Linux focused evidence at one assigned worker/thread,
8192 MiB and unchanged heartbeat/recursion limits, not complete feature assurance.

Callback check `20261212T014047-1eed6d5413ec` narrowed the remaining memory
failure to `calls_substitution`, the concrete record-reflexivity helper.
The generic primitive transport and other isolated callback declarations
reported no errors. The next focused prefix proves the `unitReaders` record
construction identity over abstract object/completion functions and instantiates
that opaque theorem at the physical callbacks. This changes only proof term
construction. The audited physical stage API remains available independently;
full completion comparison is being checked using its generic composition lemma.

## Checked complete physical completion comparison

Run `20261212T014313-5337376e0e7f` passed the full
`ProtectedPhysicalCompletion` module and a fresh audit of 215331 declarations
with only the standard foundations. This increment adds the public
`PackageCompletion.equal` theorem, discharging the complete ordinary and
expression comparisons on the structural prefix domain, including rejected
metadata, action/ordinary modes, exact outputs, full scanning and return effects.
The checked module SHA256 is
`90d7af72ec152498200cd35bbcaa9785a369512aabf604f3590f1337b2470826`.
Exact input hashes and audit/log receipts are retained under
`physical-completion-28`. Build elapsed 67.513 seconds; audit elapsed 8.234
seconds. Moving stage congruence into abstract complete contracts resolved the
ordinary-composition memory failure without changing limits or assumptions.
The unit shell and public unit facade remain pending.

The abstract callback-record construction repair also passed the complete
callback helper prefix in check 29: 123791 declarations, standard foundations
only. Its input source, hashes and fresh receipt are retained under
`helpers-29` and `physical-callback-helpers-29`. This establishes the generic and
concrete callback contracts, not yet the complete suffix or unit shell.

Complete suffix check `20261212T014735-2d5b6bbfb472` then passed a fresh
audit of 123792 declarations with only the standard foundations. It composes
the concrete callbacks through both native suffix loops while retaining exact
locals on rejected paths. Exact selected input and audit/log receipts are
retained under `physical-unit-suffix-30`. The next check restores the full
`equal_of_completions` shell; its public result is still pending.

## Checked complete Current unit shell

Full shell run `20261212T014909-a7bb10e8ecfa` passed 123797 declarations in
its fresh audit, using only the standard foundations. The public
`PackageUnit.equal_of_completions` now compares the original Current native
unit on its supplied `storage.unit`, retaining the source, selected Boolean
reader, physical callbacks, initializer cells, scratch backing and partial
metadata on every rejection path. It derives callback domains from the actual
Current specification, accepted exports, source validity and native state guard;
it requires no accepted final body/Main or final `completeMetadata` premise.
The facade still must discharge its proved callback-comparison premises.

The checked shell SHA256 is
`f5965362f50020acdcb4412910017995714625ec5c51f31161a8e4591011099e`.
Exact validator inputs, log and fresh receipt are retained under
`physical-unit-shell-31`. Build elapsed 15.171 seconds and audit elapsed 5.970
seconds at the unchanged one-worker/thread, 8192 MiB Linux settings.

## Checked public unit comparison and handoff

Final facade run `20261212T015106-4e18e1f3f372` passed
`Silver.ScalarWorkerPackageUnit` and a fresh audit of 215400 declarations using
only `propext`, `Classical.choice`, and `Quot.sound`. The entire facade import
closure matched the editor after copying the checked full unit shell into the
quiescent CPU 7 validator. The facade discharges the complete callback equality
with `PackageCompletion.equal` and exports `equal_using`, `equal`, and
`selected_equal`. The selected variant retains its explicit
`ConditionAgreement` parameter; the parent confirmed its application endpoint
discharges that parameter with the proved `PackageGlobals.observed_condition`.
No accepted final body/Main or final `completeMetadata` assumption is added.

The final facade SHA256 is
`9076d83703c993cf5d901bf7bd3cbe7193ead723140164e1a2d2b2ed7079e2a5`.
All four owned module hashes, exact validator input hashes, the log and fresh
receipt are retained under `physical-unit-facade-32`. Build elapsed 33.121
seconds; fresh audit elapsed 10.362 seconds. Validation used native Linux
x86-64, CPU 7 affinity, one managed worker, Lean `-j1`, and 8192 MiB with
unchanged heartbeat/recursion limits. CPU 3 was released after its shell audit;
CPU 7 is released after collecting this successful facade run.

This completes the bounded Current physical unit comparison. It is focused
Lean evidence, not complete feature assurance or closure of #510/#417/PR #513.
The parent retains integration, issue, review and publication ownership. All
owned increments reference #510; none change Ada or source pins. The detailed
handoff is `tmp/protected-coordination-417/510-unit-handoff.md`. Harness goal
remains null. CLI memory was unavailable and was not updated; actual live
model/effort and cost telemetry remain unavailable.
