# Original expression obligation collection — 2026-11-30

This is the implementing design for the remaining #462/#464 discharge join,
under the [accepted producer-review disposition](../../../reviews/review-expression-function-producer-20261130.md).
It is not complete source correspondence or an assertion that GNATprove has
finished. Focused check results belong in the packet's run records.

The collector reuses `Integer.Obligation` and `Predicate.Obligation`. Integer
operators retain their endpoint arithmetic checks; indexed reads retain the
index and component-range checks. An expression call contributes its own
actual-argument checks plus its declared Integer result range when applicable.
Actuals contribute their evaluation checks and the formal-subtype conversion.
Existing actuals keep the earlier schema list exactly. String slices and
Character indexing retain the scalar operand and index/slice checks; String
comparison adds the complete operands' reached-path length checks.

`callObligations` resolves the same original occurrence table, callable
declaration and formal ordering as `check`. It uses the same strict containment
test at every nested actual. The structural induction follows the existing
source-width fuel. Boolean short-circuit operands collect the right side at
the left side's reached flow; eager operations retain the incoming flow on
both sides. A failed lookup or unresolved operand contributes an impossible
schema. No callable result oracle or assumption that the whole nested list
already discharges is supplied by the final consumer.

The expression-function return uses the typed original operand and its own
occurrence table. The final conversion targets the declared result subtype.
These obligations arise at declaration admission, including unused definitions.
The source-ordered callable construction must include every declaration's list;
call-site reachability cannot remove a definition's checks. Earlier-only calls
and the existing checked execution establish the terminating definition chain;
native function-termination witnesses remain separately mandatory.

The backend interpretation is unchanged from the independent completion-boundary
review. The pinned producer translates the original local expression through
its return conversion and may add defining axioms and a body equality to the
solver context. A package completion adds its equality to the refined post;
external Main uses the standard post and the refinement mask. These contexts
are distinct. The retained package fixture has no submitted Main proof task,
so it does not demonstrate that task's concrete hypothesis contents. That
observation remains missing until an appropriate original-source fixture is
captured; the producer-source account is separately retained.

**Later observation, 23:30 UTC:** the
[admitted external Main fixture](../package-main-producer/README.md) now retains
its actual CVC5 division task and successful report. The original package
fixture's zero-task limitation remains accurate history. The new task shows
the abstract function result/declared interval and reached guard, without a
package body equality; it does not supply a universal physical completion
argument.

The endpoint must derive the schema list from admitted original source, bind
each emitted required check to its exact parent schema, and retain complete
report and termination coverage. After that derivation, the existing explicit
`boundedProofCompletes` premise supplies physical portfolio completion. Schema
validity, a successful example, and additional valid solver hypotheses provide
no solver-search bound. The successful ordinary-body job cannot replace an
expression-body job with an equal normalized schema. No new external premise,
Oracle amendment, source rewrite or broader Why3/SMT framework is introduced.

The remaining integration includes declaration traversal, raw initializer
checks, executable statement/output consumers, both original-source endpoints,
and the authoritative reader witness. The new collectors do not close those
joins by themselves. In particular, the executable byte-concatenation collector
does not replace the initializer collector's separate object-bound and
concatenation checks.
