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

## Independent review and cost

The reviewer found no blockers in `b14d2cf802` against `36d4f28422`.
The reviewer reproduced the native archive byte for byte in memory,
checked the 22 sites and direct dependencies, matched both 31-file
manifests and all recorded input hashes, regenerated the fragment
certificate text and matched the eight Lean modules and the audit receipt
to the managed run. Both replay wrappers passed syntax checks. The
[description of the countermodel](lean/README.md#source-and-hypotheses)
now names the two interfaces it satisfies. No proof input changed.

| Assignment | Result and approximate elapsed time |
| --- | --- |
| Scope advice, GPT-6.3 Astra Extra High selected | Identified the first insertion as a way to distinguish using a supplied table from constructing its entries. About 65 seconds on CPU 1. |
| Lead | Native check, comparison, integration and evidence review from about 15:25 to 15:49 UTC, overlapping other work. [Native execution](native.md#replay) took 131.04 seconds including 107.22 in the tool phase. |
| Lean, GPT-6.3 Astra Max selected | Caller contract and countermodel. The [managed run](lean/README.md#replay-and-cost) took 615.63 seconds including repairs. |
| Independent review, GPT-6.3 Astra Max selected | About 160 seconds on Linux with scripts on CPU 4. Read-only, with no new builds or proof runs. |

Runtime model and effort telemetry, token counts and billing were unavailable.
