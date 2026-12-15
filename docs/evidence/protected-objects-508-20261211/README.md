# Protected objects: original-unit producer probes, 2026-12-11

The pinned Linux GNAT/SPARK toolchain proves, compiles, binds, and executes
finite protected counter, mailbox, and Singleton examples together with the
unchanged Silver output runtime. These are bounded producer experiments for
[#508](https://github.com/berkeleynerd/silver/issues/508), within the owner's
#417 implementation authorization. They establish the producer route and
report shapes for the proposed rules; they do not admit protected source in
Silver, establish universal assurance, deliver tasking, or complete #417/#421.
The [protected-object plan](../../ravenscar-tasking-plan.md#protected-object-delivery)
and [earlier runtime feasibility](../ravenscar-feasibility-421-20261122/README.md)
remain the governing scope and runtime context.

## Exact source, configuration, and producer

The final proposed-form positives are
[counter](cases/counter-production-io/src/main.adb),
[mailbox](cases/mailbox-production-in-io/src/main.adb), and
[Singleton](cases/singleton-production-in-io/src/main.adb). Each selects exactly
three original author units: Main plus `Protected_Example` specification and
body. Each contains only the in-declarative-part `pragma SPARK_Mode (On);`;
there are no author contracts, ghost declarations, loop invariants, assumptions,
suppression pragmas, or annotated replacements. Inputs fit the existing
4,096-byte aggregate author-source limit. The mailbox and Singleton final
variants use explicit `in` modes and decimal Integer boundary literals, matching
the proposed source grammar. Earlier `*-ravenscar-io` and `*-production-io`
mailbox/Singleton controls use implicit `in` or scalar First/Last attributes;
the initial mailbox also uses Boolean'Image. They are producer controls outside
the exact proposed grammar, retained without being represented as admission
positives. `singleton-ravenscar-io` is only a preparation template, not a run.

The [project](cases/counter-production-io/probe.gpr) retains the production
`Naming` indices (`Main`, package spec, and package body each `at 1`) and selects
all six current support source files, including both bodies:
`Silver_IO`, `Silver_Arguments`, `Silver_Output_Libc`, and `Silver_Runtime`.
The [retained copies](runtime/) are byte-identical to this checkout's `src/`
files; [runtime-source-identity.json](runtime-source-identity.json) records that
comparison. `-U` proves every selected support unit even when Main does not call
its operations. Native compilation/binding uses Main's actual dependency
closure, as the current application build does.

The compiler-owned configuration is the same for proof and native build:

```ada
pragma Profile (Ravenscar);
pragma Partition_Elaboration_Policy (Sequential);
```

Each project uses `Global_Configuration_Pragmas` and the current application
compiler switches `-gnat2022 -gnata -gnato`. Native build additionally passes
`-gnatdM`, matching the current guarded-expression frontend policy. No runtime
was replaced, bootstrapped, or given privileges; these use the existing pinned
default native runtime with Ravenscar configuration. The
[source identity checks](source-identity-checks.json) compare the actual captured
proof/build input hashes, including all three author units, project,
configuration, and selected support files. Binder input ALIs and generated
binder source are retained beside each successful build.

The `*-production-*` proof runs select the installed Silver Image-overlay
GNATprove executable. Its inventory is retained in
[image-tools-inventory.json](image-tools-inventory.json). The proof options match
the current application policy, with four reserved workers instead of one,
a separate experimental output directory, and verbose logging:

```text
-U --mode=all --report=all --warnings=continue --checks-as-errors=on
--level=2 --prover=cvc5,z3,altergo --steps=100000 --timeout=0 --memlimit=1000
--no-loop-unrolling --no-inlining -v -j4
```

The source and configuration are not rewritten between proof and build.
`dev.py tool` classifies these runs as experimental; no canonical compiler
native/Lean/source-correspondence checkpoint is claimed. See the [evidence totals](evidence-summary.json), complete
[run summary](run-summary.json), [managed logs](runs/), and
[launcher records](launcher/) for actual commands, identities, outcomes, and
resource settings. The installed checkout remains at
`tmp/named-array-parameters-410`; its installation was not moved.

## Results and observations

| Final proposed-form positive | Automatic producer checks | Observable stdout, with each item on its own line |
| --- | ---: | --- |
| Counter, with direct and package-wrapper calls | 70 proved | ` 0`, ` 100`, ` 100`; 105 wrapped increments saturate and another direct increment preserves 100. |
| Mailbox, with Integer value and Boolean occupancy | 71 proved | ` 0`, `FALSE`, ` 2147483647`, `TRUE`, ` 0`, `FALSE`, `-2147483648`, `TRUE`. A second Put while occupied preserves the first value; Clear resets both fields. |
| Singleton Set/Get, with direct and wrapper calls | 69 proved | ` 0`, ` 42`, `-2147483648`. |

Each final positive builds, binds, exits zero, and matches exact expected stdout
with empty stderr. [Execution records](cases/) retain the executable hashes and
byte-level expectations; the final observation executes through the managed
runner. The mailbox updates both fields within each protected procedure.
Its wrapper named `Snapshot` performs two separate protected reads: it is a
sequential observation here, and is not an atomic two-field snapshot if later
task support permits intervening calls. No proof of cross-call coherence under
future task interference is inferred from this driver.

| Informative control | Producer result |
| --- | --- |
| Direct `Counter.Value` access from Main | Compile error: invisible selector `Value`. |
| Assignment to Value inside protected Read function | Compile error: protected function cannot modify its protected object. |
| Getter nested in `Integer'Image` | SPARK error: volatile function call in an interfering context. Whole-RHS assignments in the positives succeed, including the first assignment to a wrapper's `out` formal. |
| Silver_IO output inside Increment | High-severity potentially blocking `Silver_Output_Libc.Flush` call found through the output wrapper; proof run fails. |
| Silver_IO output through ordinary package Emit called by Increment | The same high-severity potentially blocking Flush diagnostic is found through both wrappers; proof run fails. |
| Explicit protected ceiling 0, below Main's default priority 48 | `VC_CEILING_PRIORITY_PROTOCOL` remains unproved; `--checks-as-errors=on` makes the proof run fail. Native build/bind still succeed. |

The low-ceiling executable builds, binds, exits zero, and prints the counter's
expected values despite failed static discharge. Its behavior is retained
separately from proof success. The unprivileged host has UID 1000, no effective capabilities, eight
CPUs, allowed guest mask 0–7, and a SCHED_OTHER launcher. The pinned runtime's
`Get_Ceiling_Support` requires root or CAP_SYS_NICE and explicitly ignores
ceiling locking otherwise; [host/runtime inventory](host-runtime-inventory.json)
retains the actual source hashes and relevant lines. Successful binders select
`Locking_Policy = 'C'`, `Task_Dispatching_Policy = 'F'`, and
`Detect_Blocking = 1`. With no tasks declared, this binder does not emit the
older packet's `Partition_Elaboration_Policy` assignment; configuration and
compiler/ALI evidence retain sequential elaboration. None of these observations
establish real-time scheduling, priority inheritance, enforced ceilings,
absence of environmental blocking, or hard deadlines.

## Report coverage and retained failures

[report-records.json](report-records.json) enumerates each owned entity and every
flow/proof/warning record, with retained `.spark`, SARIF, phase-one ALIs and
compiler settings, and summary reports in
each case's `proof/`. Production indexed author files emit `main~1.spark` and
`protected_example~1.spark`; support files retain unindexed names. The ceiling
obligation is owned by Main. Counter Increment also has its range-check record.
Pure getters/setters and mailbox state operations can have no proof records;
their presence in the owned-entity set and flow coverage must still be audited.
Both selected imported support specifications emit entities with empty
flow/proof record sets. All positive skip/assume collections are empty.

Main emits expected `INEFFECTIVE` advisory records for initial receiver values
and overwritten output ghost observations. Integer'Image emits the existing
`imprecise-image` warnings even through the production overlay; the initial
Boolean'Image control additionally emits `image-attribute-length`. Those initial
advisories were not hidden or relabelled as proof checks. Repeated mailbox
updates did not add a distinct receiver-overwrite diagnostic. Required failures
are retained with their actual nonzero producer/managed outcomes, never counted
as automatic discharge.

The first counter build failed because the managed runner appends `-j4` after
forwarded arguments: placing it after `-cargs:Ada` sent it to GCC. The corrected
launcher ends compiler arguments with `-gargs`. A second launch was refused by
the existing workspace lease while mailbox proof was active; no native command
ran for that refusal. Both launcher records are retained. The successful
corrected build is separate evidence, not a reinterpretation of either failure.

## Round record and reproduction

| Work | Actual assigned model/effort | Result and remaining work | Available cost evidence |
| --- | --- | --- | --- |
| Bounded producer evidence and finite examples | GPT-6.1 Sol, Extra High, as reported by the lead's live spawn | Original-unit proof/build/bind route and observable examples established; #508 language/proof design and #509–#511 admission/source/audit delivery remain separate. Initial mode/literal mismatches were corrected in separate retained variants before final runs. | Per-run wall time and actual four-worker CPU allocation in managed records; provider token/billing totals unavailable to this subthread. |

`prepare.py`, `prepare_controls.py`, and `prepare_production.py` retain the
bounded source construction; `run_probe.py`, `run_batch.py`, and
`run_followup.py` retain the serial managed route. `execute.py` verifies the
finite observations. `collect.py` copies the selected managed logs and reports,
checks proof/build input identity and runtime source identity, and creates the
summaries. Reproduction requires the existing installed checkout/toolchain;
it must use a new experimental output directory or retain the previous record
before rerunning. Native runs reserve at most four workers under inherited
CPU affinity 0–3, selected from the actual allowed guest mask 0–7. No proof,
build, task, or runtime source outside this evidence packet was edited, and no
external publication was performed by this subthread.
