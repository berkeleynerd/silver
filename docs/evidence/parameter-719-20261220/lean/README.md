# Procedure parameter insertion on the original bytes

[Issue #719](https://github.com/berkeleynerd/silver/issues/719) reaches the
**caller contract conditional on its imports**. The earliest remaining
obstacle is the first call to `Skip_At`. The private source still needs
a lexical interpretation over the longer input.

## What was proved

[State typing](ParameterState.lean) varies only the source-position
ceiling. `input_iff` derives all active record bounds from the existing
native component types and `Valid_State` clauses. `current` proves both
directions against production at 4,096. Context, package and qualifier
positions also fit. String capacity and length, integer bounds, array
storage, 141 procedures and 585 formals stay fixed.

[The import proof](ParameterImports.lean) uses the actual prefix guards to
obtain two valid spans for `Equal_Name` and a typed formal and space for
`Append_Formal` through [#716](../../names-716-20261220/PositionMeaning.lean).
[The expression body](ParameterContract.lean) then gives the exact decision
for every valid input state and both values of `Arguments`. Failure returns
`(Invalid_State, False)`. Both continuations preserve prior entries, append
exactly the parsed formal, update hiding and advance to the closing
parenthesis or semicolon. [The caller theorem](ParameterPost.lean) recovers
every runtime postcondition clause. The zero input cursor is included.

[The kernel example](ParameterSample.lean) evaluates the model on the
[complete 4,265-byte original](../../names-716-20261220/PositionSamples.lean#L40-L52).
It supplies a valid entry at 4106 with subtype `Small` at [4054, 4059),
bounds 0 through 9, and empty procedure and formal lists. The step derives
`X` at [4106, 4107), integer kind, input/output mode, type ID zero, and
closes at 4123. The caller body gives the same result under its imports.
Deriving the entry from the outer parser and installing the enclosing
signature remain open.

## Source and hypotheses

[Preparation](prepare.py) verifies the refined #708 source hashes. It
extracts the unique result type and both complete caller declarations
from lines 8991–9035, checking the single text-length substitution.
[The kernel check](ParameterShape.lean) lexes the extracted bytes,
compares the record, both headers including the contract, and the rendered
body, and checks the typed tree and its scope. [Byte comparisons](replay.py)
match the native #719 input manifest and compare the state and direct
callees to production. File identity and selection remain external checks.
The proof covers the fragment. Whole-file binding and the representation
of native active table prefixes remain assumptions.

`body_contract` takes [six callee laws](ParameterImports.lean) plus #716
interpretation and links. [Bodies.library](ParameterCallees.lean) derives
those laws from normalized expression equations on the wider domain,
lookup meanings, `Array_Type_At`, `Function_Type_At`, and call identities.
Lexical primitives and visibility name comparisons are already normalized
in these premises. `model_bodies` witnesses consistency. `caller` also
requires the named implementation's equation to the checked body. These
are conditional statements about arbitrary implementations.

[The countermodel](ParameterBoundary.lean) changes only `Skip_At` beyond
4,096. It satisfies production [`HeaderLexical`](../../../../proof/Silver/ProcedureDeclarationParameterLibraries.lean#L30)
and this experiment's [`Library 4096`](ParameterImports.lean#L36).
It retains the #716 metadata interpretation at 4,265. It returns zero
instead of 4106 and the checked tree rejects the input. This proves
the old premises insufficient. The example makes no claim about a
native defect. Next isolate the
[lexical interpretation](../../../../proof/Silver/ComposeLexical.lean)
for trivia and the zero-aware adapter, separating source and position
limits from word lengths and payload limits. Longer input admission,
native arithmetic at other limits and complete compiler assurance
remain outside this experiment.

## Replay and cost

From a configured Linux runner, set `D` to this absolute directory and
`STAGE` to the [retained #667 checkout](../../public-table-705-20261220/retained/README.md).
Select two available CPU IDs after inspecting the managed summary.

```sh
python3 -B scripts/dev.py paths
python3 -B scripts/dev.py runs status --limit 2
CPUS=0,1 STAGE="$STAGE" bash "$D/run.sh" "$(mktemp -d)"
```

[Run 20261220T153049-97dfc3ef7491](receipt.txt) used CPUs 0–1, two
workers, Lean 4.34.1 with two threads and warnings as errors. It verified
the retained imports, rebuilt three small #716 modules from checked hashes,
the fragment certificate, eight new modules and the audit. **41,752
declarations in 432 Silver modules** passed with only `propext`,
`Classical.choice` and `Quot.sound`. The consolidated wrapper was
syntax-checked separately. The recorded run invoked the same preparation,
compilation and audit functions incrementally.

Managed time was 615.63 s including editing, with 124.88 s of successful
Lean commands and 34.70 s in eight failed attempts. Repairs covered a
reserved field name, the original import proof's local heartbeat setting,
case splits across hypotheses, a zero qualifier, conditional rewrites
and namespace and tactic diagnostics. GPT-6.3 Astra Max was selected.
Live model settings, token usage and billing were unavailable.
