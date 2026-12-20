# Separate procedure and formal storage checks

[The #705 proposal](../../public-table-705-20261220/scale/README.md)
calls for two distinct declarations in the [#708 private reader](../variant/README.md).
[setup.py](setup.py) prepares that variant afresh for each build.
The normal build retains its 141 procedure and 585 formal slots.
Each reduced build sets just one of [those two constants](../../../../src/silver_procedure_bindings.ads#L13-L16)
to one. All three use the same adapter and markers.

[check.py](check.py) inserts a copy of the [original Update declaration](../../main-capacity-689-20261220/family.py)
renamed to Step with formal Sum before Update with formal X.
Main still calls Update. Leading whitespace keeps Update and X at the
same offsets in the two equal-length inputs. Positions below are
one-based byte offsets with exclusive ends.

[Storage_Hit](storage_hit.adb) runs only after the corresponding equality
in [Procedure_Declaration_At](../../../../src/silver_output_profile.adb#L9568-L9572)
evaluates true. It prints the guard, both occupancy counts, the incoming
name span and the argument-form flag, then returns True. The order of
the short-circuit checks stays intact. [Storage_Test](storage_test.adb)
queries both Local_Procedures and Accepts at source lower bounds 1 and
11. On acceptance it checks metadata validity, both lookups where
applicable, formal slices, empty effects and reconstruction of the
entire table. Python checks both name spans and spellings, mode, kind,
bounds, type ID, guard events, capacity values and outcome. Each
rejection must leave the complete public table equal to Empty_Metadata.

## What the private reader returned

The [27 observed rows](results.txt) use the same nine source hashes in
all three builds. With both tables at normal capacity the three pairs
produced two complete entries and no storage events.

| Pair bytes | Step | Sum | Update | X |
| ---: | --- | --- | --- | --- |
| 411 | [117,121) | [123,126) | [244,250) | [252,253) |
| 4,096 | [3802,3806) | [3808,3811) | [3929,3935) | [3937,3938) |
| 4,265 | [3971,3975) | [3977,3980) | [4098,4104) | [4106,4107) |

Each reduced build reached its own guard at Update with one procedure
and one formal installed. There were four direct-form events per pair,
one for each API at each string lower bound. Accepts returned False
and Local_Procedures returned Empty_Metadata. No other case fired a
marker. All builds accepted Update alone at 284, 4,096 and 4,265 bytes.
All rejected a duplicate procedure name, a bad Main footer and the
4,266-byte pair with empty metadata.

The table shows managed run IDs and elapsed seconds for the native
tool phase on Linux x86-64. Each check includes Python and nine binary
launches. The builds and checks all completed successfully.

| Procedure slots | Formal slots | Build | Seconds | Check | Seconds |
| ---: | ---: | --- | ---: | --- | ---: |
| 141 | 585 | `20261220T142503-a83926b3aaa5` | 11.789 | `20261220T142634-4fea7247dfae` | 0.284 |
| 1 | 585 | `20261220T142726-0f3a168597f1` | 3.781 | `20261220T142803-b42bea3b4212` | 0.260 |
| 141 | 1 | `20261220T142939-0cf65c2a6f6d` | 3.697 | `20261220T143005-77af9e214a8d` | 0.237 |

## Why the formal limit uses a conversion

The first formal build, `20261220T142826-7196f63ed9c8`, stopped during
compilation. With `Max_Formals := 1` as a static bound, GNAT rejected
[First + 1 and Index + 1](../../../../src/silver_output_profile.adb#L7318-L7348)
as outside Formal_Index at 7320:57 and 7349:25 in the marked copy.
Both expressions follow returns for the last index. The added context
clause shifts the line numbers by one. No executable ran in that trial.

Using `Positive'Value ("1")` for the bound compiled without changing the
lookup routines. The adapter printed 141 and 1 for the table maxima.
Comparison of the generated sources and projects confirmed that each
successful reduced build differed from the normal build on just its
respective constant line. These fixtures exercise the declaration guard.
They do not test exhaustion inside a single procedure's parameter list.

## Reproduce on Linux

Export `R` as the configured runner checkout and choose a new directory
`$work/storage` under an existing directory. From the repository root run

```sh
packet=docs/evidence/native-positions-708-20261220
bash "$packet/storage/replay.sh" "$work/storage" > "$work/storage.log"
grep -F '.adb | ' "$work/storage.log" | cmp - "$packet/storage/results.txt"
```

For the separate compiler diagnostic, the following build is expected
to fail with the static singleton.

```sh
bash "$packet/storage/replay.sh" "$work/literal" "$PWD" "$packet/variant/prepare.py" literal
```

The default [replay.sh](replay.sh) command runs the positive control before preparing either
reduced build, stopping on any failure. It keeps Ada 2022, assertions
and overflow checks, a 65,536 KiB stack limit, and two managed workers
on CPUs 0 and 1. The upstream variant's changes.json and changes.diff
describe its initial preparation. The extra edits for storage are in
setup.py. Use only the stated fixtures. These are native observations
on instrumented copies, with no new proof claim or production change.

The first two successful pairs and the failed literal build used an
earlier generator and launcher. The retained versions also select a
nonstatic singleton for the formal control and allow separate replay
of that diagnostic. All four regenerated source and project sets
matched their corresponding original workspaces byte for byte.
