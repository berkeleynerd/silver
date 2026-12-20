# A guarded increment through the standalone Silver driver

**[Research #712](https://github.com/berkeleynerd/silver/issues/712) · Linux x86-64 · 2026-12-20**

The **same 4,265-byte Main** that the unchanged driver rejected passed
admission, proof, report checks, compilation and execution in the private
driver. Both drivers succeeded with the 4,096-byte control. The longer
input adds whitespace. It exercises actual source positions beyond the
current limit without increasing the work in the application. It gives
no general assurance about larger applications. Production stays at
4,096 bytes.

## Path through Silver

The [materializer](prepare.py) starts with the [refined reader](../native-positions-708-20261220/README.md)
and the [procedure name guard](../standalone-policy-710-20261220/README.md).
Only four lines in the private [driver](../../../src/silver.adb) change.

| Line | Purpose |
| ---: | --- |
| 775 | Read Main into the private 4,265-byte fixture buffer. The platform reader observes an extra byte for overflow. |
| 136 | Allow Compile to receive that length. Keep every other precondition. |
| 290 | Give the Main snapshot comparison the same space as the input. |
| 67 | Permit either the existing package buffer length or the private Main buffer length in Same_Source. Preserve exact equality. |

The original [compile-time paths](../../../scripts/bootstrap.py) for the
installation's Alire context and Image overlay remain in use. Each build
gets its own source directory, generated bindings and workspace root.
The script recomputes the runtime source binding from its own copies.
Main was the only application unit. Package discovery returns the empty
name beyond its old guard and the separate null reader declines the
longer original. The standalone output reader identifies the local
procedure. This gives no coverage of general package discovery, null or
interactive Main, tasking, package buffers or complete grammar safety.

The driver's [unchanged command](../../../src/silver.adb#L274-L289)
uses all units, 1,000 MiB per prover, one job, 100,000 steps, no time
limit in GNATprove and no inlining or unrolling. The earlier direct #710
control used 4,000 MiB. The application proof in this test required no
such change. The indexed project, the six library snapshots and Main
matched the expected originals. Each publication had five complete reports,
19 flow checks, 48 proof checks and 158 valid Why3 leaves in six sessions.
Two leaves belong to the real range check in Main.Update.

| Driver and input | Result | Check line and column | Traced compile s | Sampled peak KiB |
| --- | --- | --- | ---: | ---: |
| Control 4,096 | Executed successfully | 67, 18 | 14.678 | 519,204 |
| Private 4,096 | Executed successfully | 67, 18 | 14.960 | 518,416 |
| Private 4,265 | Executed successfully | 70, 18 | 15.082 | 518,568 |

[The same generator](../main-capacity-689-20261220/family.py) puts Update
at byte 4,098 and X at 4,106. The later Main has SHA-256
`e16f1fc742e85a319edd208717b17f51388cf30b77fbeafc23ba6115fb8fda85`.
The trace shows one original read and three snapshot reads by the driver.
The first precedes proof. After the proof child returned, the driver
opened Main's report and the four library reports, reopened the six
runtime sources and read Main again. After build it reopened Main and
the six sources before publishing. Both GNAT frontends and both
gnat2why invocations selected the snapshot. The native build used
`-gnatdM`. The harness then ran each published executable in a separate
process and checked for zero exit and empty output.

Those observations identify file opens and final bytes. The comparisons
in [Same_Source](../../../src/silver.adb#L63-L80) and the trusted private
workspace assumption remain necessary. We did not record every read
buffer or attest the executable.

## Negative controls

The unchanged driver rejected the 4,265-byte input before creating a
workspace. The private driver rejected a 4,266-byte input, an increment
by two that can exceed the declared range, and a different closing
procedure name. Each returned status 2 and opened only the original among
the selected files.

A third build uses the identical private Ada units. Only the Alire command
prefix adds a [test interceptor](inject.py). Each fault uses a fresh
workspace with the same 4,265 bytes. Each returned **3** and withheld
all three publication paths.

| Injected condition | Last observation |
| --- | --- |
| Tool exits 17 before proof | The Alire shell returned 1. Silver reported verification failure. |
| Withhold Main's report after successful proof | The runtime reports remained. The driver reported missing proof evidence and skipped the build. |
| Change U to u at byte 4,098 after proof | All five reports were read. Main differed before build and compilation never began. |
| Make the same change after a successful build | A binary existed inside the private workspace. The final Main comparison failed and the driver withheld publication. |

The case change preserves Ada spelling equivalence while changing the
bytes. The tests distinguish an unpublished file from a published
executable. They say nothing about the cause of an unexplained tool
failure. [#88](https://github.com/berkeleynerd/silver/issues/88) still
needs a justified classification of resource outcomes.

## Private driver proof

The first private build `20261220T144640-31445ffca9c0` failed at
line 67. The membership test combined a universal integer length with
two typed bounds. [The pilot](https://github.com/berkeleynerd/silver/commit/c2e4f8f542)
is retained in the archive. Two equality comparisons have the intended
domain and compiled successfully. A subsequent scheduler conflict
started no validation. Separating the configured runner from #713
resolved the conflict.

These inspections concern the **compiler's own driver**. The application
runs above used the driver's actual application proof command throughout.

The focused check of `Same_Source` proved four flow and eight proof
checks with 35 valid leaves. The first whole driver-unit experiment
added a 100,000-step budget and disabled inlining and loop unrolling.
It proved all 46 flow checks and 238 of 239 proof checks. The remaining
assertion was [the proof command check](../../../src/silver.adb#L587),
inside `Silver.Compile`. At `def'vc.200` all three provers hit their step
limits. The counterexample attempt timed out. Four further goals had
no attempts. The 1,280 leaves thus include five unproved leaves.
The evidence gives no indication of memory exhaustion.

The [project compiler policy](../../../scripts/check_evidence.py#L99-L101)
uses a 60-second timeout, 4,000 MiB per prover and the CVC5, Z3 and
Alt-Ergo portfolio without those three experimental restrictions.
[The recheck](recheck.sh) used that policy on the same private inputs
in a fresh output directory. It selected `silver.adb` alone. These
are experimental checks, outside the production evidence path.

## Replay

From this revision, use Python with assertions enabled.

```bash
p="$PWD/docs/evidence/driver-712-20261220"
python3 -B "$p/verify.py"
```

[The verifier](verify.py) reconstructs the successful builds' Ada
sources, checks their input hashes and replays [the recorded evidence](records.json.xz).
It reuses the [#689 application checks](../main-capacity-689-20261220/replay.py)
and checks the selected opens, tool calls and injected outcomes. It
rejects an altered snapshot, a lost final library read, spurious
publication and broken proof status. [The collector](record.py) checks
the journals and original on-disk files, including the archived pilot
script. Paths are normalized. Offline replay does not reproduce host
binaries or the comparison of host paths with generated bindings.

To repeat the native experiment, use a configured Linux x86-64 checkout
R with matching scripts, runtime sources, installed Image tool overlay and
toolchain. Use [the same strace setup](../main-capacity-689-20261220/README.md)
with R, TRACE and TRACE_LIB exported. The runs used the configured
regression checkout after the initial pilot. Check managed availability
first. The scripts bind all descendants to CPUs 4–7, use four workers
and a 64 MiB stack. The [outer observation guards](../segmented-positions-20261220/paired/runner.py)
did not fire. The elapsed times include tracing. Peak memory uses sampled
aggregate resident pages and can count shared pages more than once.

```bash
set -euo pipefail
lab=$(mktemp -d)
for v in candidate control fault; do
  bash "$p/build.sh" "$lab/$v" "${v/candidate/local}"
done
for v in candidate control fault; do
  bash "$p/test.sh" "$lab/$v" "$lab/test-$v"
done
bash "$p/prove.sh" "$lab/candidate" snapshot
# The exploratory driver run failed on the recorded host. Retain its output.
bash "$p/prove.sh" "$lab/candidate" driver || echo "Inspect the experimental failure"
MASK=4-7 JOBS=4 bash "$p/recheck.sh" "$lab/candidate"
```
