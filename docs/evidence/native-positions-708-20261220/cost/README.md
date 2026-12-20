# Memory cost of the two #708 reader builds

This measures the [control and first private reader](../variant/README.md)
on Linux x86-64. The later literal repair and the storage controls are
separate experiments. Each measurement covers the entire one-file
adapter, including public table construction, acceptance, shifted input,
assertions, and the independent defining reader.

## Measured cost

At 4,096 bytes the two builds had the same observed stack peaks and
copy counts. Moving to 4,265 bytes in the private reader increased
the primary reading by **352 bytes**. The secondary reading and the
two counts stayed fixed. Rejecting a bad footer still incurred the
cost of scanning the declarations and body.

| Input and path | Primary bytes | Secondary bytes | 129,072-byte copies | 19,208-byte copies | RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Idle, both builds | 2,144–2,160 | 0 | 3 | 3 | 3,564–3,676 |
| 284 bytes, both accepted | 6,322,080 | 401,696 | 707 | 37 | 10,364–10,532 |
| 4,096, control accepted | 6,329,696 | 401,696 | 707 | 37 | 10,516–10,624 |
| 4,096, private accepted | 6,329,696 | 401,696 | 707 | 37 | 10,476–10,588 |
| 4,097, control rejected | 603,296 | 128 | 3 | 5 | 3,832–3,968 |
| 4,097, private accepted | 6,329,728 | 401,696 | 707 | 37 | 10,516–10,624 |
| 4,265, control rejected | 603,616 | 128 | 3 | 5 | 3,820–3,932 |
| 4,265, private accepted | 6,330,048 | 401,696 | 707 | 37 | 10,420–10,632 |
| 4,266, both rejected | 603,616 | 128 | 3 | 5 | 3,796–3,972 |
| Bad footer at 4,096, both rejected | 6,329,696 | 401,696 | 707 | 33 | 10,292–10,444 |
| Bad footer at 4,265, private rejected | 6,330,048 | 401,696 | 707 | 33 | 10,388–10,472 |

[All readings](observed.json) cover 96 fresh processes in managed
run `20261220T142636-d42435577c78`. The observers were built in
`20261220T142336-4d9b938ff9c4` using GNAT 16.1. The two copy sizes
account for **91,964,600 requested bytes** per accepted process.
The adapter queries both `Local_Procedures` and `Accepts`, each on
the original string and again on a rebased string. These counts include
all four queries and the other work in that process. The idle sample
already recorded three calls in each size class.

## Generated code

The 36 GNAT representation reports matched after removing the new
fixture constant's size and alignment. Both builds use 129,072 bytes
per `Parser_State` and 19,208 bytes per procedure table, with 141
signatures of 20 bytes and 585 formals of 28 bytes. The 1,083 stack
report rows matched after replacing build paths and ignoring the
numeric part of generated `<built-in>:E…b` and `<built-in>:B…b` labels.

| Generated wrapper | First fixed subtraction from RSP | Larger GNAT frame entry | Static memcpy sites at 129,072 bytes |
| --- | ---: | ---: | ---: |
| Declaration_At | 1,290,768 | 1,290,800 static | 10 |
| Procedure_Body_At | 1,458,760 | 1,458,832 dynamic, bounded | 14 |

GNU objdump 2.46.1 gives the same instructions below in both binaries.
The two excerpts show the System V x86-64 byte-count argument in
`%edx` just before each call.

```asm
631fb: mov    $0x1f830,%edx
63200: mov    %rcx,%rsi
63203: mov    %rax,%rdi
63206: call   4800 <memcpy@plt>

95c6a: mov    $0x4b08,%edx
95c6f: mov    %rcx,%rsi
95c72: mov    %rax,%rdi
95c75: call   4800 <memcpy@plt>
```

The generated `Declaration_At` and `Normalized` wrapper disassemblies
match. In `Procedure_Body_At` six comparisons change from `0x1001`
(4,097) to `0x10aa` (4,266). The stack adjustments and copy sites
match. The rebasing wrapper `Normalized` also subtracts a variable
amount from RSP and calls `system__secondary_stack__ss_allocate`.
Fixed prologues alone cannot establish peak usage. To inspect the
full targeted code, compare the pairs of `*.asm` files in
`$work/measure/control` and `$work/measure/positions`.

## Reproduce

Build the two readers first. In the same shell with `R` exported and
`$work` set, use fresh `probes` and `measure` directories.

```sh
cost=docs/evidence/native-positions-708-20261220/cost
bash "$cost/build.sh" "$work/probes" "$work/control" "$work/positions"
bash "$cost/measure.sh" "$work/measure" "$work/control" "$work/positions" "$work/probes" "$PWD"
```

Both scripts use managed jobs on CPU 2, one worker at a time, with a
65,536 KiB stack limit. [probes.py](probes.py) verifies the build inputs
against the two manifests, creates separate observer adapters and checks
that all 17 Silver object files in each are byte-identical to the
corresponding ordinary reader objects. The ordinary builds are untouched.

[measure.py](measure.py) checks the two sets of representation and stack
reports, writes three targeted disassemblies per original binary and runs
each case three times in fresh processes. It checks the exact public and
independent output before recording a sample. The fixture bytes come
from [the same Main generator](../../main-capacity-689-20261220/family.py)
with one guarded increment. The bad footer replaces `end Main;` with
`end Fail;` at constant size. The idle process has no file argument.

## What the observations mean

* **Primary stack.** GNAT binder `-u1` and `GNAT_STACK_LIMIT=32768` fill
  a 32 MiB region of the environment task's stack with a pattern and
  scan it at termination. We report the deepest changed byte estimated
  by that analyzer. Unwritten space and matching words can be missed.
  The base address is approximate. The instrumented adapter increases
  the compiler's own dynamic frame estimate for `Read_Table` from 208
  to 368 bytes. The `Check` estimate stays at 78,064 bytes. No adjustment
  is subtracted.
* **Secondary stack.** After closing the file, the test adapter reads
  `GNAT.Secondary_Stack_Info.SS_Get_Max` before printing the measurement.
  This is GNAT's per-task high water in bytes, including allocation
  rounding. It does not measure reserved capacity.
* **Resident memory.** [rss.c](rss.c) runs the ordinary executable through
  a small native parent and reads the child's Linux `wait4` maximum RSS
  in KiB. This keeps the Python driver and the analyzer's memory writes
  out of the observation. RSS includes code, runtime, I/O and resident
  data. Page residency varies between runs.
* **Copies.** [copies.c](copies.c) uses the GNU linker's `--wrap=memcpy`
  only in the observer adapters. It records calls requesting exactly
  129,072 or 19,208 bytes and forwards each call unchanged. This includes
  unrelated objects of equal size and initialization, adapter, runtime
  and shutdown activity up to the counter report. Inline copies, other
  sizes and library-internal calls outside the linker's wrapping scope
  are absent. These observations cannot establish a total traffic budget.

All values are specific to the checked binaries, fixtures, compiler
and host. They establish no stack guarantee for arbitrary Silver inputs.
