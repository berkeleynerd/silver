# What could Google Anneal teach Silver?

[Research index](https://github.com/berkeleynerd/silver/issues/622) ·
[Shared comparison with Rattle and CompCert](rattle.md) ·
[Current Silver guarantees](../../oracle.md)

The question for an AI software factory is whether we can let an AI find
a proof while keeping the meaning of success outside its control. A proof
can be perfectly valid and still establish the wrong requirement.

[Google Anneal at `694bbfacf0`](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/README.md)
checks Rust programs using Lean 4. In its
[starter example](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/trusted/cargo-anneal/assets/scalar/request.json),
the [program](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/trusted/cargo-anneal/assets/scalar/lib.rs)
returns zero. The [specification](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/trusted/cargo-anneal/assets/scalar/Spec.lean)
requires that result and termination. The [proof](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/trusted/cargo-anneal/assets/scalar/Proof.lean)
must establish a statement the verifier generates from the captured
program, specification and selected scope. Its
[import rules](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/docs/workspace-composition.md#L78-L108)
prevent the specification from depending on the proof.

Anneal is [alpha software](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/docs/alpha.md#L11-L40).
It reasons about the Rust compiler's intermediate representation (MIR).
Its [experimental profile](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/docs/alpha.md#L215-L230)
has more limited evidence of agreement with a reference model. Record the
profile, checks, assumptions and scope for each comparison. A result for
one function says nothing by itself about a whole crate, the delivered
machine code or Silver's source correspondence.

## First comparison

Start with the [key pickup rule](rattle.md#can-a-safe-program-give-the-key-to-the-wrong-player).
Assume a single transition, with owner 0 meaning free, valid owners 0, 1
and 2, and eligible claimants 1 and 2. Treat other claimants as invalid.
Agree on the integer domain before comparing results. For instance, use
the same signed 32-bit claimant type for all three candidates.

| Owner before | Claimant | Required owner after | Mistake this case exposes |
| --- | --- | --- | --- |
| 0 | 1 | 1 | Refusing every claim |
| 0 | 2 | 2 | Always choosing player 1 |
| 1 | 2 | 1 | Overwriting an existing owner |
| 0 | 3 | 0 | Accepting an invalid player |

These examples help a reviewer check the rule. A proof would have to cover
the entire declared domain. Check the same rule against a wrong recipient
and an implementation that always refuses. Then keep the code fixed and
change only the definition of eligibility. The review should distinguish
a wrong result, a changed requirement and an inconclusive proof attempt.
This exercise leaves scheduling, delivery and simultaneous players open.

## What success would offer Silver

These are possible benefits of research. Silver has not adopted Anneal,
application-level Lean proofs or a new approval process.

**[Comparable costs · #622](https://github.com/berkeleynerd/silver/issues/622).**
We could compare what it costs to deliver the same rule correctly in
Silver, Rattle and Rust checked by Anneal. Counting retries and review
would reveal when an apparently fast solution leaves more work for people.

**[Reusing proofs · #624](https://github.com/berkeleynerd/silver/issues/624).**
A small edit could leave unrelated work intact. Changing who qualifies
for the key would still trigger a fresh check of every result that relied
on the old definition, even if the rule's wording stayed the same.

**[Choosing what to prove · #625](https://github.com/berkeleynerd/silver/issues/625).**
Silver could generate the exact question to check from the selected code
and a separately stated rule. It could distinguish facts it can discover
itself, such as a valid number range, from decisions only the game designer
can make, such as who deserves the key.

**[Faster feedback · #626](https://github.com/berkeleynerd/silver/issues/626).**
Measuring [each stage separately](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/docs/alpha.md#L725-L741)
could show whether time goes into starting tools, finding a proof, checking
it or reviewing the result. That would tell us where a change could save
time without dropping checks.

**[Correct game behavior · #631](https://github.com/berkeleynerd/silver/issues/631).**
We could catch a program that gives the key to the wrong player even when
every number is valid and only one player holds it. The stronger result
would say who gets the key for every permitted input.

**[Testing the verifier · #632](https://github.com/berkeleynerd/silver/issues/632).**
Deliberately changing a correct program to award the wrong player could
tell us whether a check still detects that error. A timeout would count
as an unanswered question. A harmless edit should still pass.

**[Checking the model · #635](https://github.com/berkeleynerd/silver/issues/635).**
An [independent point of comparison](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/docs/how-anneal-earns-trust.md#L88-L106)
could reveal a mistake shared by an AI-written model and its tests. We
could also identify which parts of the checker must remain independent
of proof scripts for the result to mean what the reviewer expects.

**[Optional stronger proofs · #638](https://github.com/berkeleynerd/silver/issues/638).**
Developers might keep writing ordinary Silver while an AI separately
proves a critical rule or all stated requirements for one operation.
First establish that automatic Bronze and Silver checks still cover all
inputs when the extra proof is missing, wrong or unfinished. The extra
work must preserve all safety checks and execution behavior. Check the
Oracle's limits on supplied facts and uses of Lean. A separate file alone
cannot establish compatibility.

**[Protecting the requirement · #641](https://github.com/berkeleynerd/silver/issues/641).**
A reviewer could see if the AI made a proof easier by quietly excluding
player 2. A [weaker rule can still be provable](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/THREAT_MODEL.md#L228-L252).
People would still judge whether a proposed change matches their intent.

**[Readable verification reports · #642](https://github.com/berkeleynerd/silver/issues/642).**
Someone comparing two releases could see which rules were proved, which
assumptions changed and which checks disappeared. As with
[Anneal's receipt comparison](https://github.com/google/anneal/blob/694bbfacf0d2e21181de4801a125525951070bff/docs/alpha.md#L783-L811),
checking a report for consistency cannot establish who produced it.

The [factory pilot](../evidence/factory-pickup-644/README.md) exercises
the reporting boundary on actual Silver applications. The
[research plan](factory.md) separates proof search and presentation from
the verifier's responsibility for defining and checking the claim.
