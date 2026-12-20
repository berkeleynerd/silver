# From a name span to a formal parameter

**[Research #719](https://github.com/berkeleynerd/silver/issues/719) · Linux x86-64 · 2026-12-20**

The [#716 experiment](../names-716-20261220/README.md) supplied a
procedure table. Here the model starts with **no formals** and a valid
parser state pointing at byte 4,106 of the same 4,265-byte original.
It inserts the defining occurrence of `X`, records its mode, bounds and
type, and returns the cursor just after the closing parenthesis.
The outer parser still has to produce the entry state.

* [The private native check](native.md) establishes every clause of
  `Procedure_Parameter_Step`'s contract under its imports. It covers
  failure as well as successful continuation. Its 22 checked sites
  match the retained production sites after accounting for line numbers.
* [The Lean argument](lean/README.md) separates parser positions from
  table and value capacities. For every valid state in the parameterized
  domain, the interpreted body gives the precise failure, separator or
  closing result under its callee equations. The checked source is a
  fragment of the refined #708 file. The two proof systems retain
  their [correspondence assumptions](../../assurance.md#mechanical-proofs-and-their-correspondence).

## Where the existing result stops

The first call, `Skip_At`, must handle zero and skip trivia on the whole
original. [A checked counterexample](lean/ParameterBoundary.lean)
obeys the old lexical interface and has correct procedure metadata.
It returns zero on the longer input, causing the caller to reject.
That example shows why correctness on the old domain is insufficient.
It does not describe the behavior of the actual native reader.

A general implementation needs lexical and parser contracts on the
same original and position representation, including comments,
termination, failure and the end cursor. Independently extending a
fixed fixture allowance through further helpers would leave the
aggregate byte ceiling and tool limits unresolved. The production
choice remains open in the [roadmap](../../../roadmap.md#unbounded-programs).
