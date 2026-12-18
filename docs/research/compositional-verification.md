# Can a room change leave session proofs intact?

**Assessment for [#601](https://github.com/berkeleynerd/silver/issues/601) · 2026-12-18**

Yes, for a caller safety argument that uses only facts the new rule still
guarantees. A change to a pickup reward can preserve the argument that
session code increments a bounded result safely. It changes what the
player sees. A rule that sends the result to a different player also
changes delivery, even with identical types, global reads and writes.
Both edits require checking the new implementation and its behavior.

**Keep a fresh whole-application proof and build.** Try smaller ordinary
functions first. On [Linux](../evidence/composition-601-20261218/README.md)
a pair of large rule functions took 33.3 seconds. Four pairs in the same
package took 19.7 seconds and four pairs in separate packages took 19.8.
The split cost time on smaller inputs. The measurements support limiting
the size of each proof problem. They give little reason to build a
cross-project proof cache now.

These are exploratory Ada/SPARK library workloads. Silver still admits
[one optional package](../../language.md#bounded-library-packages) with
Main, **4,096 bytes total**, 63 shared arithmetic or concatenation
operators and the existing per-expression limits. This assessment makes
no change to the [Oracle](../../oracle.md), admission, tool settings or
the [capacity deferrals](../../roadmap.md#unbounded-programs).

## What to separate

The [driver](../../src/silver.adb#L148-L155) creates a fresh workspace.
It selects original files and verified libraries for a single project,
then runs [whole-project proof and native compilation](../../src/silver.adb#L245-L280).
Keep that reference path. Compare it with a bounded subset of
[#457](https://github.com/berkeleynerd/silver/issues/457) in which Main
calls two independent packages by qualified name. Each has an actual
specification and body, disjoint static scalar initialization and pure
block functions. Exclude inter-package calls, dynamic elaboration, mutable
shared state, tasks and I/O from this first experiment. Both designs
charge original bytes and operators once across the application. Nothing
is granted a fresh allowance at a package boundary.

Keep three records distinct.

1. **Derived interface.** Resolve each declaration to unit, kind, original
   span and identity, including subtype identity, formal order, names,
   modes, by-copy semantics, bounds and results. From executable guards,
   assignments, calls and verified library contracts derive initialization,
   possible reads and writes, definite assignments, output and rejection
   conditions, allowed failures and any value or event relation used by
   callers. Compute transitive effects bottom up over the finite acyclic
   call graph. Where only a declared range is established, callers must
   handle every value in it. Generate no source annotations, synthetic
   bodies or hidden assumptions. If required information cannot be
   derived for the proposal, stop that extension.
2. **Facts actually imported.** The pinned producer prepares
   [entity-level work](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L507-L606).
   An [ordinary pure function](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L7839-L7923)
   exposes a logical application to arguments and read state with result
   constraints. Visible [expression bodies](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L8052-L8069)
   can add equations even with `--no-inlining`. Imports follow
   [transitive visibility and refinement](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/why-inter.adb#L585-L610).
   [Global and initialization analysis](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow_generated_globals-phase_2.ads#L109-L120)
   consumes transitive ALI data. A direct dependency list in a report
   cannot establish the complete solver context.
3. **Evidence for one job.** Bind every result to the current source,
   imports, policies, generated goals and their actual disposition.
   The same list of source sites can yield different solver problems.
   In the [guarded function comparison](../evidence/scalar-expression-calls-444-20261130/deep-expression-functions/README.md)
   both forms had 63 charges and 64 reported checks. The expression form
   took 547.376 seconds with 27 extra defining axioms. The block form took
   15.830. Conversely, an [external Main](../evidence/scalar-expression-calls-444-20261130/package-main-producer/README.md)
   proved division under `X > 0` without the private body equation.
   The backend also proved the mixed-sign `X /= 0` variant that Silver
   rejects. Solver success cannot decide membership.

## Who proves what

| Scope | Obligations on the original program |
| --- | --- |
| Unit and body | Check every declaration, initializer, branch and body, including unused routines and unreachable source under the language's path rules. Establish type and range safety, initialization, termination where required, permitted calls, effects and return behavior for all declared inputs and fitting states. Account for run-time checks on intermediate expressions and conversions. |
| Call site | Resolve the exact target and actuals. Check every permitted evaluation order, conversions, input domains, disjoint writable actuals, aliasing with implicit globals, writable results, copy-back and failure paths. Preserve facts about untouched cells. Forget facts about possibly written cells and apply only proved post-call facts. Cover every edge even if several edges share a claim. |
| Whole application | Re-read original bytes, binding and visibility. Check unique identities, file selection, dependency closure, all permitted elaboration orders, disjoint initialization, activation, binder order and runtime/library selection. Reconcile global flow, all effects, topology, external outcomes, aggregate budgets and the complete inventory before accepting proof or building. |
| Physical job | Check both proof phases, ALIs, native SPARK coverage and assumptions, generated work, splits and eliminations, diagnostics and required reports against the same source inventory. Check compilation, link and runtime selection against it too. Reconcile warnings by the applicable policy. A missing task needs an explanation even when every emitted check passes. |

**State matters across calls.** In the [Silver controls](../evidence/composition-601-20261218/admission.py)
`Update` tests `Stored < 9`, calls `Touch`, then increments `Stored`.
`Touch` calls `Leaf`. Changing `Other := 1` to `Other := 2` leaves that
guard useful. Changing just the leaf to `Stored := 9` destroys it. The
same signatures and call graph now admit a possible range error. The
compiler rejected this variant and accepted the added second guard.
Recompute the write set through both calls.

**A game also has ordering and identity requirements.** A future chat
or world update must bind recipients to live sessions, prevent delayed
messages reaching a reused slot, and serialize competing pickups so an
item changes hands only once. Recheck full queues, disconnects, rejection,
partial output, failure and recovery against the specified observable
traces and approved environmental assumptions. The current
[procedure summary](../../proof/Silver/ProcedureEffectSummary.lean#L8-L32)
only distinguishes possible output and assured rejection on invalid input.
A domain-specific game invariant needs a separate derivation. Run-time
safety alone says nothing about who received a message.

The [#422 worker proposal](https://github.com/berkeleynerd/silver/blob/964c7b2d20c430149dcb5e095e2784b5f7d89072/docs/jorvik-reassessment.md#L173-L209)
also needs global counts of potential callers, queue and barrier rules,
lock ceilings, mandatory service, release limits and interference over
every finite execution prefix. If Take captures 101 and the feeder offers
102 before the worker resumes, the caller must still get 101. Preserve
caller-owned storage through immediate or queued service and copy-back
outside the protected action. Computation can overlap other work. Claim
must acquire a fresh lock and preserve pending 102. Allow indefinite
waiting. Local proofs supply no fairness or delivery guarantee.

## When reuse would be sound

For now, run the complete job afresh. In a research comparison, distinguish
reuse of a mathematical lemma from reuse of a native proof result.
An old lemma can describe any conforming callee. An old solver answer
requires the **same proof problem**, with verified provenance.

Keep an immutable manifest of all original file identities, exact bytes,
unit order, resolution, dependencies and derived interfaces. Include the
compiler, catalogue and proof rules, tool binaries and drivers, target and
host, GPR and configuration files, flags, solver portfolio, limits, split
policy, libraries, runtime, external assumptions and relevant environment.
Record the Lean version, imported declarations and source correspondence
for reused theorems. Bind this manifest to the proof, reports and build.
A digest identifies inputs for comparison. It cannot establish meaning.

A possible later optimization is to regenerate complete flow and proof
tasks on the **new** job. For each original occurrence compare its full
task bytes, import closure, assumptions, policy and every split against
a successfully discharged old task. Revalidate all dependencies against
the new source. Require a proved mapping of the old result to the new
job before any reuse. Until that mapping exists, a whole-job mismatch
requires fresh proof. Never ignore paths, names or locations without a
proved semantics-preserving normalization.

| Change | Required response |
| --- | --- |
| Unchanged inputs | Recompute membership and the global inventory, validate the entire manifest and each result. Compare any replay with an isolated fresh job. A warm return alone proves no new work. |
| Private implementation edit | Reprove the body, its interface guarantees and elaboration. Recompute global flow, effects, budgets and observable behavior. A caller safety lemma survives if it uses only preserved guarantees. Recheck any imported equation or changed goal, including transitive users. Rebuild from current originals. |
| Interface, effect or recipient change | Invalidate reverse dependencies through all callers, including aliases, newly visible bodies, event observers and global initializers. Recompute closure on both old and new graphs to catch removed edges. Re-establish affected safety and behavior even if a signature or write set happens to match. |
| Missing or stale evidence | Discard reuse for absent, extra, duplicate, unexplained, failed or inconsistent evidence. Isolate the workspace and reprove from the originals. A disagreement with the fresh inventory blocks the optimization until explained. A valid member that fails verification is an implementation defect. |

[Why3 can reuse a proved goal before checking attempted limits](https://github.com/AdaCore/why3/blob/9390baf120ef260547dfa14f08e11c890b203d9c/src/gnat/gnat_main.ml#L126-L148).
Give the reference run its own empty object, proof and session directories,
without shared caches or replay. Compare source-indexed obligations and
all split outcomes, including legitimate static eliminations. Compare
actual generated contexts as well. In this experiment an old work order
passed the site census and failed comparison with the fresh translation.
Two jobs can both omit the same check. An independently derived source
inventory and [trusted generation premises](../trusted-boundary.md#static-task-tool-contract)
are still needed.

## What Lean can carry forward

- Generalize [original unit spans](../../proof/Silver/ApplicationUnits.lean#L13-L57)
  and the [shared scan](../../proof/Silver/ApplicationAdmissionBudget.lean)
  to a finite map of exact files, preserving unit-local lexical boundaries.
  Prove a total decision equivalent in both directions to the declarative
  rules and to the actual [SPARK reader](../../src/silver_application_units.ads)
  and analyzer. Cover rejection, identifier resolution and stable renaming
  of local indices into disjoint global identities.
- [Checked definitions compose by induction](../../proof/Silver/ScalarProcedureComposition.lean#L134-L153).
  [Body soundness, write confinement and locality](../../proof/Silver/ScalarCallPackageBody.lean#L13-L35),
  [routine composition](../../proof/Silver/ScalarControlPackageRoutine.lean#L109-L188)
  and [library extension](../../proof/Silver/ScalarCallPackageLibrary.lean#L35-L96)
  give useful local steps. Locality compares two stores for one body.
  Prove a replacement theorem quantifying over **every implementation**
  satisfying the derived interface. Show each actual body satisfies it,
  instantiate each edge, then compose elaboration, Main and effects.
  Re-establish preservation and realization of the edited program's
  observations. Do not assume equivalent behavior across edits.
- Construct the finite inventory from physical sources before reading
  reports. Give each occurrence a unique unit, owner, position and
  ordinal. Extend [coverage](../../proof/Silver/ProtectedToolPipeline.lean#L13-L96)
  in both directions. Each emitted check must refine an original schema.
  Each required schema must have complete generated coverage or a justified
  elimination. Include structural and global duties and all subgoals of
  a split. Prove validity, fragment membership, terminating mathematical
  [discharge](../../proof/Silver/ProtectedToolSafety.lean#L176-L207)
  and correspondence to the real producer/consumer and build path.
  A [consistency model](../../proof/Silver/ProtectedToolModel.lean#L10-L46)
  supplies no timing bound for native solvers. Re-establish applicability
  of the [external completion and preservation premises](../assurance.md#automatic-completion-and-the-external-boundary)
  to every permitted composition and its actual contexts.

User annotations, injected contracts, substituted stubs, dropped checks,
approving a program because a solver accepted it, or requiring manual
proof on a cache miss would violate the Oracle. Any eventual compiler or
owned library change still needs verified SPARK, automatic Bronze and
Silver discharge, Lean correspondence and independent review.

## Where size still matters

Shrinking a function can reduce the largest Why problem while increasing
total work. Caller fan-in, nested visible definitions and a single dense
routine can still grow with the program. The finite reader, global effect
tables, stack and task storage, proof and report buffers, GNAT physical
and virtual source positions, binder, Why identifiers and intermediate
arithmetic require separate bounds. Account for simultaneous live data
by process and phase as in the [retained-tool study](retained-tool-capacity.md).
More available RAM cannot change an identifier width.

For example, substituting a larger source constant S in existing arguments
immediately encounters these constraints.

- The [uniform range lemma](../../proof/Silver/ComposeObligations.lean#L45-L51)
  uses [32,767](../../proof/Silver/GuardedObligations.lean#L22-L36).
  At 16 KiB, twice S already exceeds that value. A separate guarded
  [three-term bound](../../proof/Silver/GuardedObligations.lean#L65-L81)
  fails earlier.
- The [initializer argument](../../proof/Silver/ScalarInitializerStringGeometry.lean#L82)
  uses [a binding limit](../../proof/Silver/ComposeAtomAdmission.lean#L28)
  giving (⌊S/12⌋ + 1) × S = 5,726,797,824 at 256 KiB, beyond
  signed 32-bit Integer. The [native masks](../../src/silver_package_bindings.ads#L17-L120)
  alone would use about 81 MiB per metadata table at ideal bit packing,
  from ⌊S/32⌋ × (2⌊S/7⌋ + ⌊S/32⌋) bits.

These projections expose proof and representation work. They establish
no safe new threshold. Separate total source from value, expression,
state, depth and report limits before parameterizing the proofs.
[#90](https://github.com/berkeleynerd/silver/issues/90) and
[#91](https://github.com/berkeleynerd/silver/issues/91) retain those
questions. [#119](https://github.com/berkeleynerd/silver/issues/119)
remains deferred.

## Smallest useful follow-up

If selected, compare a complete Main and two pure rule pairs in one
package with the same pairs in two independent packages, keeping both
within the **existing aggregate budgets**. Use the current legal shape
as the control and the second as an Ada/SPARK probe. Include an unused
body, an edited reward, a changed public range, and a stale dependency.
Check fresh full proof, build, binder and observed results before comparing
incremental work. Stop at fresh verification if a dependency cannot be
reconstructed or the extra bookkeeping outweighs repeated solving.
[Scaling toward 256 KiB](../evidence/composition-601-20261218/README.md#next-measurements)
is a separate experiment. Neither investigation is required to start
the proposed worker work. Further implementation needs owner selection.
