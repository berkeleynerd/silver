# Two builds of the standalone reader

This [#708 study](https://github.com/berkeleynerd/silver/issues/708)
uses the [#705 adapter](../../public-table-705-20261220/native/read_table.adb)
on the original one-procedure fixtures. Production still rejects sources
over 4,096 bytes. The private build stops at the last fixture, 4,265 bytes.
Use only the specified fixtures. The wider helper domains expose unresolved
range obligations on other inputs.

## Rebuild on Linux

Run from the checkout root with `R` exported as the configured checkout
for `scripts/dev.py`. Use two fresh directories under an existing `$work`.

```sh
variant=docs/evidence/native-positions-708-20261220/variant
bash "$variant/build.sh" "$work/control" "$PWD" --control
bash "$variant/build.sh" "$work/positions" "$PWD"
```

Each build uses CPUs 0–2, three reserved workers and a 65,536 KiB stack
limit. [build.sh](build.sh) keeps the original project and its Ada 2022,
assertion and overflow switches. The compiler also records per-function
stack use and representation data in `obj/*.su` and `obj/*.rep`. The
`-gargs` terminator keeps the runner's job count out of GCC's options.
The pre-existing lower-bound warning at `defining.ads:48` remains.

[prepare.py](prepare.py) takes the same arguments to materialize only
the sources. It checks a digest of the sorted input paths and SHA-256
digests before writing. All 31 Silver files from the 17 linked units
and the proof-containers project match `58c6bc3fd7`. The five adapter
files and harness project match `465cd5097f`. Each output directory
contains a unified `changes.diff` and a `changes.json` listing the
input paths, both digests for each file, original line numbers, exact
before and after text, and counts by purpose. The unmodified Silver
control and the private variant each produce `bin/read_table`.

## Changes in the private copy

The variant edits 277 source lines in 15 Silver files. It adds
`Silver_Profile.Fixture_Max_Length` with value 4,265 after the
unchanged `Max_Source_Length`. Both original 4,096 constants remain.

| Where | Changes | Purpose |
| --- | ---: | --- |
| Silver_Profile specification | 1 | Add the fixture constant |
| Text preconditions in the table below | 267 | Replace only the upper bound of `Text'Length in 1 .. Max_Source_Length` |
| Silver_Package_Bindings.Valid_Name | 1 | Apply the qualified fixture bound to the same text test in this executable predicate used for name hiding |
| Silver_Output_Lexical.Cursor | 1 | Allow 1 through 4,266 including the exclusive end |
| Literal_Position in Silver_Output_Lexical, Silver_Integer_Literals and Silver_Scalar_Literals | 3 | Allow 0 through 4,266 including failure |
| Silver_Output_Profile.Normalized, Form_Result and Read_Form | 3 | Use the same upper bound for rebasing, the ghost definition and the executable entry test |
| Silver_Output_Profile.Expression_State.Depth | 1 | Replace the inherited position type with `Natural range 0 .. Max_Source_Length + 1` to preserve the 0 through 4,097 counter |

| Reader or helper | Spec preconditions | Body preconditions |
| --- | ---: | ---: |
| Silver_Array_Bindings | 7 | 0 |
| Silver_Function_Bindings | 3 | 0 |
| Silver_Integer_Literals | 2 | 8 |
| Silver_Names | 5 | 5 |
| Silver_Output_Lexical | 20 | 0 |
| Silver_Output_Profile | 0 | 193 |
| Silver_Procedure_Bindings | 3 | 0 |
| Silver_Scalar_Expressions | 8 | 3 |
| Silver_Scalar_Literals | 2 | 8 |

The 267 sites include 66 on static ghost helpers. The output profile
edits end before application parsing at original line 9810. The other
32 text tests in that body, seven in the separate Silver_Profile
recognizer, one in package metadata validation and 17 qualified task
tests are unchanged. Shared cursor subtypes still affect clients of
those declarations. This study exercises only standalone Main.

Both copies of the adapter add visibility for `Tables.Effect_Summary`
and assert `P.Effects = Tables.No_Effects` for every accepted fixture.
Only the variant changes the length assertion to the fixture bound.
The output format, shifted-input check, table reconstruction and test
of the entire empty table on rejection are unchanged.

## Why this is limited to the fixtures

The storage formulas, payload and literal values, operand and operator
limits, array cells, group counters and exponent limit are unchanged.
The fixture-specific guard permits later coordinates without increasing
the 141 procedure slots or 585 formal slots. For general inputs the
former size argument that every declaration fits a table no longer
follows from the physical length bound.

For example, a quoted run of 4,097 ordinary letters fits the new text
bound. [Literal_Length](../../../../src/silver_output_lexical.ads#L322-L337)
must still return a capacity at most 4,096.
[Match_Sized_Literal](../../../../src/silver_output_lexical.adb#L130-L171)
increments that same constrained value. Its widened precondition alone
cannot guarantee safety. A long run of opening parentheses can also
exhaust [Opening_Run.Additional](../../../../src/silver_scalar_expressions.ads#L225-L246)
or [the group counters](../../../../src/silver_output_profile.adb#L783-L823)
without consuming the operator budget.

The checks here observe the public reader on exact fixture bytes.
Changing the bound changes proof domains and source correspondence.
Generalization would require discharging range and contract obligations
through every affected caller, showing that all permitted compositions
fit the chosen storage or providing suitable guards, and reestablishing
the Lean correspondence and automatic proof guarantee for the actual
source. Current production proofs cover the original implementation.
