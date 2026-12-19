# Scalar worker computation

[Language rules](../language.md#scalar-worker-computation) ·
[Example](../samples/scalar_worker/) · [Runtime](scalar-worker-runtime.md) ·
[Capacity](evidence/scalar-workers-619-20261218/capacity.md) ·
[Milestone 31](https://github.com/berkeleynerd/silver/milestone/31)

A static worker can call one ordinary function between receiving and
publishing a value. In the [example](../samples/scalar_worker/protected_example.adb)
the feeder offers a player code, the worker decodes it and the protected
object awards a key to the first eligible player. Only the two protected
calls access the shared state.

```ada
task body Worker is
   Request : Integer;
   Candidate : Integer;
begin
   loop
      Gate.Take (Request);
      Candidate := Decode (Request);
      Gate.Claim (Candidate);
   end loop;
end Worker;
```

## What happens between the calls

| Event | Value held by the worker | Protected state |
| --- | --- | --- |
| The feeder offers 101 | No completed call | Code 101 is pending |
| The entry services the worker | The result slot holds 101 | Pending is clear |
| The feeder offers 102 | The worker still owns 101 | Code 102 is pending |
| The worker calls Decode | The candidate is 1 | Code 102 is pending |
| Claim acquires the object | The worker supplies 1 | Owner becomes 1 if free. Code 102 is still pending. |

If the worker calls first, it can queue. An offer can then perform
both the first and second rows under one lock. The waiting caller
owns the result even when the feeder executes the entry. Copy-back
and computation can occur before the feeder releases the lock.
The next protected call always acts on the state at its own acquisition.
The [example theorem](../proof/Silver/ScalarWorkerExample.lean)
covers both declaration orders and service paths.

This is a silent, untimed application. Use `silver compile` with
`samples/scalar_worker/main.adb` and an external observer that can
stop the executable. The null Main returns while the partition
remains active. A bounded observation verifies startup and silence.
The ordering example above follows from the program and execution
model. The executable does not print its state. A worker may wait
indefinitely.

## Limits

Use the original three Ada/SPARK units, one protected object, one
ordinary Integer function and exactly two static workers. Either task
can be declared first. Complete both in declaration order. The existing
[compiler configuration](protected-objects-report-capacity.md#producer-and-audit),
Sequential elaboration, aggregate 4,096 bytes and 63 charged operators
are unchanged. The entry writes one full Integer on every path.
Both protected procedures and the entry must be safe over every
declared cell and input domain. The function has no calls, loop,
shared state or external effects. Its local variables and guarded
arithmetic follow the [package routine rules](../language.md#bounded-library-packages).
For example, `Result : Integer := Command;` may read the input
as soon as the function starts.

The two private values are assigned afresh in every completed cycle.
The worker has no user-selected branch around its three statements.
There is no general task body, extra entry caller, timed combination
or session I/O. The [roadmap](../roadmap.md#playable-multiplayer-mud)
separates this step from interactive commands and two-user chat.
The [Rosetta assessment](../rosetta/assessment-scalar-workers-20261219.md)
tracks the precise construct in [#640](https://github.com/berkeleynerd/silver/issues/640).

## Proof and reports

The [assurance account](assurance.md#scalar-worker-computation) connects
the original reader, complete source duties and all finite prefixes.
Both worker declarations have a ceiling and a nontermination proof.
The two task locals and the entry output each need an initialization
witness. The ordinary function needs termination evidence even when
all its scalar checks are eliminated. The publisher and the function
may ignore their input. A diagnostic can change the owning routine's
Effects claim. It cannot replace a witness.

The native driver checks the package report, assesses the original
ALI files from both phases, then checks Main and the fixed libraries
before building. Both acquisitions give a single locking target.
The computing worker's direct call set contains three distinct
callees. Their ALI order can vary. The [independent audit](../scripts/check_evidence.py)
also checks the ordered calls and private data path in the Why loop,
matches generated scalar sites to SPARK and compares the corresponding
SARIF results with multiplicity. See the [control cases](evidence/scalar-workers-619-20261218/README.md)
and [trusted boundary](trusted-boundary.md#scalar-worker-boundary).

## Delivery plan

The [Linux validation and review](evidence/scalar-workers-619-20261218/delivery/README.md)
cover the two task orders, full compiler proof, complete Lean audit,
regression results and [review dispositions](evidence/scalar-workers-619-20261218/delivery/findings.md).
The [runtime comparison](evidence/scalar-workers-619-20261218/delivery/product.md)
identifies both executables and the limits of the external observations.

Check the source reader, worker execution and report policy on both
declaration orders. Reject changed owners, missing witnesses, invalid
name bindings and uninitialized reads. Compare the original application
units with both ALI phases, Why work orders, SPARK records, SARIF and
linked code. The combined checkpoint requires complete Linux compiler
and Lean audits, regression coverage, bounded observation of both
executables and independent review. Recheck applicability whenever
source, tools, policy, runtime or fixtures change.

The [original feasibility study](jorvik-reassessment.md#smallest-useful-language-proposal)
and [owner decision](session-memory.md#2026-12-18--implement-scalar-worker-computation)
set the scope of [#615](https://github.com/berkeleynerd/silver/issues/615).
The [delivery order](../roadmap.md#near-term-feature-queue) separates
runtime qualification, binding, execution, report checks and review.

## Review outcome

The [independent closing review](evidence/scalar-workers-619-20261218/delivery/closing-review.md)
found no remaining blocker. The [twelve resolved findings](evidence/scalar-workers-619-20261218/delivery/findings.md)
cover the audit of producer names and advisories, witness counts,
capacity and evidence references, ceiling obligations, owner identities,
source checks, the initialization contract, regression coverage and
the language rules for reading an input. The reviewer also confirmed
that the sample declares Decode in the visible package specification.
The worker holds both private values.

## Deliberate limits

* The fixed loop assigns both locals before each use. Retaining values
  across iterations or branching around a call would require invariants
  for the additional control paths. Multiple arguments, other result
  types, procedure calls and shared effects would also require new
  aliasing, copy-back and call-chain proofs.
* One entry caller and one object keep the queue bound at one.
  Additional callers or objects change the scheduling and lock-order
  arguments. Call wrappers and nested locks would change which
  protected action owns an effect and which resources it can acquire.
  See the [profile assessment](jorvik-reassessment.md#which-restrictions-earn-their-cost).
  Combining this loop with the [periodic form](periodic-workers.md)
  would also require accounting for elapsed time while the caller waits.
* Interactive text and network I/O need explicit failure and lifetime
  rules. The [two-user chat milestone](../roadmap.md#playable-multiplayer-mud)
  keeps those requirements visible. The [Rosetta comparison](../rosetta/assessment-scalar-workers-20261219.md)
  explains why the worker alone completes none of the three tasks.

## Merge and additional review

[PR #658](https://github.com/berkeleynerd/silver/pull/658) merged on
2026-12-19 with the exact tree of `b8597e3514`. After the
[delivery review](evidence/scalar-workers-619-20261218/delivery/README.md),
Gemini Carbon High examined activation, queued service, lock boundaries,
source correspondence and automatic proof. The static review found no
blocker. The lead checked both linked products against their 53 recorded
hashes each and the independent reader rejected 37 evidence mutations.

Two suggested checks would improve diagnostics at most. Narrower warning
locations cannot replace range or initialization evidence. A format check on the body checksum would catch
a missing record. In a substitution test both phase copies came from a
different body and still had a well-formed checksum. The [trusted boundary](trusted-boundary.md#scalar-worker-boundary)
requires stable inputs in a private workspace. Neither suggestion changed
the delivery or justified another proof run.
