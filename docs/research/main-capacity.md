# What can Silver predict before proving one Main?

**Stop at project discovery.** For [#689](https://github.com/berkeleynerd/silver/issues/689)
we can calculate exactly when one project reader's position arithmetic
fits **given its live files**. We cannot yet establish which files,
generated configurations and allocations a fresh invocation will use
from the proposed inputs alone. Even with identical Main bytes, a
one-byte difference in temporary directory length changed the calculated
native starting position by 8,192. The [Linux evidence](../evidence/main-capacity-689-20261220/README.md)
also shows how a build can succeed after losing a mapping file.

The [owner's direction](../session-memory.md#2026-12-20--remove-the-silver-byte-ceiling-within-proven-tool-limits)
remains feasible to investigate. These results justify **no increase**
to 4,096 bytes. They leave the [Oracle](../../oracle.md), application
proof and build, payload limits and deferred #119 work unchanged.

## Two kinds of growth

The [family](../evidence/main-capacity-689-20261220/family.py) has one
original Main, no user packages and one local procedure. It imports
Silver_IO without calling it, so the actual project includes six library
sources. Update takes an in-out integer in 0 through 9. Each of one to
four steps increments it only below 9. Both bounds matter for **all**
entry values, even though Main supplies 1. If the guard holds, the sum
lies in 1 through 9. Otherwise the value is unchanged. Induction preserves
the range at every step and on return. This semantic argument leaves the
actual translation, required checks and automatic discharge to verify.

* Padding one step from 284 to 4,096 bytes moved the addition from line 8
  to 67. The generated Why model grew by 15 bytes with the same 447 node
  occurrences and two solver goals. The 4,095 and 4,096 byte originals
  even shared an ALI checksum, model and object. Compare the original
  bytes independently.
* At 4,096 bytes, going from one to four steps produced 747 occurrences
  and eight goals. A bound on whitespace alone misses the extra work.
  These measurements cover four small bodies. They do not predict how
  arbitrary control flow or proof search scales.

## A conditional position rule

In the [classic GPRbuild reader](../evidence/main-capacity-689-20261220/discovery/README.md),
charge each distinct retained file of length n the least aligned extent
including its EOF, `q(n) = 4096 × (floor(n / 4096) + 1)`. Reuse of a
live buffer costs no second extent. Let L be the sum of prior extents in
**that process**. The signed position operations through Main fit exactly
when

```text
L + length(Main) ≤ 2,147,479,551
```

The [Lean proof](../evidence/main-capacity-689-20261220/lean/README.md)
covers arbitrary retained lists and the last advance after indexing EOF.
Checking only that EOF fits in a signed 32-bit position misses this advance.
The [earlier 2 GiB failure](../evidence/segmented-positions-20261220/paired/README.md#a-reproducible-stop-before-proof)
already fails at the preceding file length conversion.

The three proof children each retained one generated configuration after
the project under the observed path model. Native fallback retained two
distinct paths. With matched templates and seven-digit PIDs, increasing
the temporary root length from 1,097 to 1,098 moved both native files
from 8,191 to 8,192 bytes. L changed from 20,480 to 28,672. The last
mathematical Main lengths passing these operations became 2,147,459,071
and 2,147,450,879 respectively. Only a 4,096-byte Main ran in these two
tests. The larger numbers illustrate the inequality. They say nothing
about the largest safe program.

## Where the argument stops

Indexed naming lets GNATprove's GPR2 parent skip parsing Main at discovery.
It still processes the project, companions and tool configuration. A
fresh process must select the expected compiler and runtime, process its
embedded knowledge base and construct project tables. The subsequent
classic readers must realize the predicted path reuse, fallback and
allocation bounds. The first missing implication is from a checkable
installation, environment and original to **bounded discovery behavior
for every allowed fresh run**. A successful trace fixes one outcome after
the fact. Treating a single prefix as fixed across installations or
temporary roots fails even on this family.

Even granting that implication leaves separate obligations.

| Stage | Evidence and remaining question |
| --- | --- |
| Readers and native compilation | File size cannot guarantee a complete read. Account for premature EOF, virtual addressing, line table growth while the old array is live, every frontend's own runtime and generated sources, names, syntax trees, transformations, stack, emitted code and metadata. The [earlier frontend study](segmented-positions.md#what-failed-and-what-worked) explains why location identity needs its own argument. |
| Proof and diagnostics | The [R92 comparison](../evidence/main-capacity-689-20261220/retained/README.md) matches the project, libraries and selected tool inputs. Grammar, paths and startup differ. Bound generated and discarded terms, identifiers, splitting, counterexamples, retries, messages and storage across all checks. The [earlier fallback](../evidence/segmented-positions-20261220/README.md#three-silver-builds) shows why these runs' first-attempt successes cannot justify omitting retries. |
| Reports | Audit the five expected reports and both endpoints before projection discards proof trees. Prove complete generation and accurate attribution, account for raw and retained bytes, depth, counters, truncation and report collection after errors. Maintain the [automatic completion guarantee](../assurance.md#automatic-completion-and-the-external-boundary) for the entire admitted domain. |
| Binding and linking | In the [two long paths](../evidence/main-capacity-689-20261220/README.md#the-binder-warning), the binder received only a suffix of a mapping path. It warned, then used the same observed ALI paths and produced the same executable as in the other three runs. This leaves fallback correctness, other exchange rows, dependencies, object and linker ranges and temporary storage open. |

## Next discriminating test

Keep the 284-byte control and one pinned installation. Specify exactly
which environment variables, directories and metadata may vary. Compare
two fresh workspaces of equal path length first. Account for both hits
and misses, embedded database identity, selection, all generated names
and contents, and peak live storage including simultaneous old and new
tables. Then vary one path or PID width across a predicted boundary,
including the mapping row. Derive an upper bound or exhibit the first
unaccounted branch. A mismatch at fixed length would rule out
exact prediction from lengths alone. A conservative bound could still
cover both outcomes. Passing examples still require the corresponding
source argument.

The probes are inexpensive at this scale, about 31–33 managed seconds
each with tracing. The costly part is establishing that fresh process
choices and allocations stay within the proposed classes. A controlled
recipe has fewer cases than unrestricted inherited search paths. If it
requires changing the supported environment or driver, present that choice
before implementation. Increasing the family, running giant proofs or
restarting the whole [deferred study](source-cap.md#what-survives-from-the-deferred-capacity-study)
would leave the first gap in place. [#91](https://github.com/berkeleynerd/silver/issues/91)
remains open.
