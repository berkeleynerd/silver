# The two endpoints of the 32-cell check

[Issue #686](https://github.com/berkeleynerd/silver/issues/686) ·
[Original observations](../../source-cap-623-20261220/workload/README.md#the-concrete-completion-gap-for-635) ·
[Proof and negative controls](lean/README.md)

**There is a terminating argument for this family.** A single interval
suffices after each assignment. This narrows the automatic completion
question from #635 to a concrete interface. A producer must extract that
argument from an actual application and demonstrate that its checks cover
the same sites as the original proof job. The experiment handles one
family. It adds no production checker.

## How the evidence fits together

| Approach | What it establishes | Remaining premise |
| --- | --- | --- |
| Fresh whole-project GNATprove in #623 | At `p.adb:166:18`, CVC5 exhausted 3,515,000 raw units on the lower bound, Z3 proved it and CVC5 proved the upper. The untouched driver reproduced the dispatches. | Generation, translation, solver answers and completion under the pinned policy. Successful attempts alone hide the 18.15 s spent on the first attempt. |
| [Local queries](../../source-cap-623-20261220/workload/README.md#which-smaller-argument-would-suffice) | Given the final range and guard, two 133-byte CVC5 queries consumed 94 and 55 units. Dropping the guard exposed the upper-bound counterexample. | Establish those premises at the precise occurrence and retain both endpoints. These reduced queries cannot replace whole verification. |
| [Structural replay](lean/Endpoints.lean) | For every finite list of these cells, emit and check one numbered join per cell and a fixed suffix. Prove both conclusions without SMT search. | Lean's kernel, the stated integer semantics and correct extraction of the typed goal. One join per cell means linear record count. Indices themselves grow. The 5.033 s tool phase includes proof compilation and the fresh audit, not per-program replay latency. |

## Binding to the retained instance

Run `python3 -B bind.py` here. The [offline comparison](bind.py) pins
the [#623 archive](../../source-cap-623-20261220/workload/probes.tar.xz),
reuses its independent site and dispatch audit and reconstructs all
3,319 original source bytes. The specification gives the by-copy
integer range. There are 32 distinct body variables. Each is read once
as the next input to a join, then written back. No subsequent join
reads that cell again. The final guard and addition occur after all
joins. The proof permits every initial combination in range, including
states other than the initial digits and Main's literal.

The comparison reconstructs **all tokens** in the three saved formulas,
checking both split goals against the report, session and dispatched
names. For CVC5, negating the universally quantified implications asks
for a counterexample. Each flag is forced by the comparison and each
fresh X is forced by the corresponding arm. The last flag must be true.
The two tasks end in different inequalities. For Z3, free input
constants and asserted ranges replace the outer binders. The asserted
equalities and conditional steps constrain the same trajectory. Unused
references and result temporaries can be assigned the indicated values,
including the auxiliary constrained only on the true arm. The solver
is asked for a violation of the lower inequality again. Thus a retry
cannot fill in a missing upper endpoint.

The comparator rejected a changed increment and a space using stale
source evidence, a narrowed SMT premise, a wrong join, a changed retry,
a missing or duplicated session goal, a missing dispatch and a duplicate
lower formula substituted for the upper. Additional SMT whitespace
preserved the comparison. The trusted inputs remain the archived bytes.
This tokenizer serves only the exact simple driver output in this fixture.
The mapping from expected source and solver templates to the Lean model
is reviewed manually. No general Ada parser, translation proof, or
independent validation of a solver's internal proof object follows.
The original ineffective-assignment warning remains. The [separate Silver run](../README.md#three-silver-builds)
built these exact files with the advisory visible. This offline comparison
leaves its classification unchanged.

A production proposal would have to cover writes through aliases, calls,
interference, loops, all other checks and their eliminations, then show
that the actual producer always uses the verified rule. Keep the current
tools and the existing trusted completion premise. This result supplies
no waiver for a timeout or missing proof.
