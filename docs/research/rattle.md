# What does it cost to deliver a correct application?

[Research index and workloads](https://github.com/berkeleynerd/silver/issues/622) ·
[Multiplayer roadmap](../../roadmap.md#playable-multiplayer-mud) ·
[Current guarantees](../../oracle.md)

For an AI software factory, compare **cost and elapsed time per independently
accepted application** at the same assurance scope. Fix the required behavior
before generating code. Include model use, human review, proof, retries,
failed attempts and a subsequent requirement change. Report acceptance rate,
unsupported cases and missing costs. Count overlapping wall time once.
If nothing passes, report the obstruction and the cost of the attempts.

Use [Rattle](https://github.com/berkeleynerd/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md)
as a source of designs and counterexamples. Its
[threat model](https://github.com/berkeleynerd/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md)
trusts source translation to MIR. Its backend proof has a different starting
point from Silver's [source obligations](../assurance.md#source-identity-and-automatic-program-verification).
For each comparison, name the source, the verified property, where the proof
ends and the assumptions that remain. Keep fresh whole-application checks as
the control for [proof decomposition and reuse](compositional-verification.md).

The [Google Anneal comparison](anneal.md) applies the same cost measure
to Rust checked against a separately written Lean specification. Use the
pickup rule below to compare the exact property, input domain and scope
each system can verify. A whole game and one transition are different scopes.

## Can a safe program give the key to the wrong player?

Yes. Let owner 0 mean free and let players 1 and 2 be eligible. An eligible
claimant takes a free key. Otherwise the owner stays unchanged. A program
that always refuses and one that picks the other player can both preserve
the range and keep a single owner. The input below separates all three.

| Initial owner | Claimant | Required result | Always refuse | Give to other player |
| --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 0 | 2 |

For [#631](https://github.com/berkeleynerd/silver/issues/631), specify the
transition independently and include occupied, invalid and successful cases.
Check that the successful case is reachable. Use the
[SPARK levels](../../references/spark/16.1/docs/ug/en/usage_scenarios.rst)
to distinguish a selected Gold property, such as preserving an occupied
key's owner, from Platinum coverage of every functional requirement for
this transition. Neither proves that a queued request will be served.

## Can stronger claims leave automatic assurance intact?

The [Oracle](../../oracle.md) excludes application contracts and proof
annotations. [#638](https://github.com/berkeleynerd/silver/issues/638)
first assesses [a separate requirement and proof](anneal.md#first-comparison)
bound to the original units. Compare that design with possible future
SPARK aspects such as `Post` and `Contract_Cases`.
Admitting annotations would require explicit owner approval of an Oracle
amendment and corresponding admission, proof and source changes.
The [capacity modes proposed in PR #147](https://github.com/berkeleynerd/silver/pull/147)
address a different question about resource limits.

* **Mandatory checks.** A proposed `Pre` excluding zero must never rescue an
  unguarded division on a domain containing zero. Demonstrate independent
  admission, flow and safety for the full original domain and call chain.
  Preserve the same sources for proof and compilation.
* **Execution.** [GNATprove reads assertions under `Ignore`](../../references/spark/16.1/docs/ug/en/source/assertion_pragmas.rst#L55-L94).
  GNAT's `Disable` skips their analysis too. Neither switch proves isolation.
  Account for evaluation, exceptions and effects of any enabled check in
  mandatory assurance. Stop if an optional claim can hide a safety defect.
* **Evidence.** Bind each claim to its requirements, source and tool inputs.
  Distinguish proved, refuted, unresolved and uncovered cases. A timeout
  gives no counterexample. Review the requirements independently of the
  generated code, including a check for vacuous success.

## How far could CompCert carry the proof?

Silver currently [invokes GNATprove and GPRbuild](../../src/silver.adb#L258-L277)
and [trusts native code generation](../trusted-boundary.md#trusted-computing-base).
[Vélus](https://velus.inria.fr/) provides a precedent for compiling a
different source language through CompCert.
[#636](https://github.com/berkeleynerd/silver/issues/636) compares keeping
the existing GNAT pipeline, validating individual translations and proving
a lowering to Clight, a C intermediate language with formal semantics.

1. Trace one sequential guarded division on Linux x86-64, including zero,
   the minimum signed value divided by −1, rounding and evaluation order.
   Require an observable distinguishing case for a wrong translation.
2. Connect the original Ada/SPARK bytes, Lean semantics, actual SPARK
   implementation and Rocq semantics. Establish defined target behavior.
   CompCert 3.18 has a [Clight entry point](https://github.com/AbsInt/CompCert/blob/14d616046360a0b2611ebdfc2f98368af402e1f7/driver/Compiler.v#L156-L167).
   Its [top-level theorem](https://github.com/AbsInt/CompCert/blob/14d616046360a0b2611ebdfc2f98368af402e1f7/driver/Compiler.v#L446-L452)
   starts at CompCert C and assumes successful compilation. Identify the
   checked argument needed at the chosen entry point and account separately
   for successful compilation throughout the admitted domain.
3. Trace the [abstract assembly boundary](https://compcert.org/man/manual001.html)
   through printing, encoding, linking, loading and execution in
   [#637](https://github.com/berkeleynerd/silver/issues/637). Test whether
   a changed instruction or relocation would be detected. Distinguish
   validation of one binary from a general proof. Identify remaining ABI,
   runtime, machine and operating system assumptions.

Account separately for elaboration, I/O, shared memory and task scheduling.
A sequential example cannot justify a worker runtime. Check macOS separately
and review [licensing](https://github.com/AbsInt/CompCert/blob/14d616046360a0b2611ebdfc2f98368af402e1f7/LICENSE)
before any commercial proposal. Some definitions have LGPL terms. The
complete compiler requires a separate agreement for commercial use.
