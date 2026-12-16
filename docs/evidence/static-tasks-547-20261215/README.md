# Indexed static-task producer probes, 2026-12-15

The three fixed Linux x86-64 [#547](https://github.com/berkeleynerd/silver/issues/547) cases
proved, compiled, and bound using original indexed Ada/SPARK units. The
bounded runs exercised persistent executables. This is producer feasibility
evidence for the
owner-authorized [#418](https://github.com/berkeleynerd/silver/issues/418)
increment. General admission, concurrent prefix safety, report auditing, and
the canonical compiler checkpoint have their own delivery criteria.
[Tasking plan](../../ravenscar-tasking-plan.md#static-task-delivery) ·
[Oracle](../../../oracle.md)

## Source and run identity

Each case contains Main and one `Protected_Example` specification and body.
The only author pragma is `SPARK_Mode (On)`. Main executes `null`. A private
Integer cell starts at zero with range `0 .. 100`. Increment and Decrement
use executable boundary guards. Each named library-level task repeats one
unconditional direct protected procedure call. The project indexes all three
units `at 1` and uses `-gnat2022 -gnata -gnato`. The shared configuration file
supplies `Profile (Ravenscar)` and `Partition_Elaboration_Policy (Sequential)`.
Native compilation also passes `-gnatdM`.

| Case and call topology | Source bytes | Managed proof run | Managed build/bind run | Discharged checks, whole summary / application `.spark` proof records |
| --- | ---: | --- | --- | ---: |
| [Pair](cases/pair-production-io), Producer → Increment, Consumer → Decrement | 976 | `20261215T013652-49e32bbee4a5` | `20261215T013739-e17741550cea` | 72 / 6 |
| [Single](cases/single-production-io), Producer → Increment | 687 | `20261215T013759-caebae72339e` | `20261215T013854-15793ca28bd4` | 69 / 3 |
| [Shared](cases/shared-production-io), Producer and Other → Increment | 802 | `20261215T013826-2128fd0b4bfb` | `20261215T013923-7968d147e083` | 71 / 5 |

All six managed runs succeeded with four requested, automatic, and actual
workers under inherited guest affinity 0–3, within the eight-CPU allocation.
The proof jobs used the installed Image-overlay GNATprove FSF 16.1.0 and the
native jobs used GNAT FSF 16.1.0. The installation was at
`tmp/receipt-native-532` (`397e1cf5eee6f6b8c876713f1605822ae3e227d8`).
The GPRbuild binary reports 26.0.0 and is installed by the Alire 26.0.1
package. The managed runner used `tool` for each job and classified the direct
GNATprove jobs as experimental. [Run and tool records](records.json) ·
[Proof classification](../../proof-iteration.md)

The SHA-256 of each author unit, project, configuration, and six selected
Silver support sources matches the prepared proof and build journals. Each
support file also matches both checkouts' canonical `src/` bytes and the
[prior protected-object runtime snapshot](../protected-objects-508-20261211/runtime/).
GNATprove `-U` analyzed the four runtime units along with the two application
units. The native link used Main's actual dependency closure, including
`libgnarl.a` and `libgnat.a`. This Main and its workers never invoke the Silver
runtime. For each indexed author unit the phase-one and final proof ALIs agree
byte for byte, and the original author dependency checksums agree across the
proof and native ALIs. All eight archived managed summary/SARIF/`.spark` files
per proof run match their workspace copies. [Hash record](records.json)

## Binder, runtime, and measured sizes

All three generated binders select ceiling locking `C`, FIFO-within-priorities
`F`, sequential elaboration `S`, and `Detect_Blocking = 1`. They elaborate the
package spec and body, invoke `__gnat_activate_all_tasks`, invoke Main after
`adainit`, and enter finalization when Main returns. The linked restricted
runtime defers thread creation to activation and waits for the activation chain
before returning to the binder. Its `Finalize_Global_Tasks` puts the environment
task into `Master_Completion_Sleep`, which accounts for persistence after the
null Main. These are dispatch and elaboration facts from the binder and runtime
source. [Binder settings and runtime hashes](records.json)

The runtime has default Ada priority 48 and uses `System.Priority'Last` (97)
for the default protected ceiling. The worker's Why ceiling assertion uses the
conservative `97 ≤ 97`. All sampled threads had UID 1000, zero effective
capabilities, CPU affinity `{0}`, and scheduling policy 0 (`SCHED_OTHER`).
The linked Linux implementation uses ordinary mutex exclusion on this
unprivileged route. `Get_Ceiling_Support` enables the ceiling protocol only for
root or CAP_SYS_NICE. The binder policy letters and producer VC therefore
describe different evidence from the host's scheduling behavior.
[Earlier runtime feasibility](../ravenscar-feasibility-421-20261122/README.md) ·
[Observation and runtime hashes](records.json)

| Case | Threads per sample | Secondary stacks | Binder secondary-stack array | Package `.spark` bytes / owners / claims |
| --- | ---: | ---: | ---: | ---: |
| Pair | 3 | 3 | 30,960 bytes | 19,447 / 6 / 10 |
| Single | 2 | 2 | 20,640 bytes | 10,380 / 4 / 6 |
| Shared | 3 | 3 | 30,960 bytes | 15,344 / 5 / 8 |

GNAT's representation report gives 960 bits (120 bytes) for the protected
object and 28,032 bits (3,504 bytes) for each task object, all aligned to 8
bytes. This is object representation size. The binders leave the primary
stack size at sentinel `-1`. The pinned Linux runtime supplies a 2 MiB default
worker stack and adds a 32 KiB alternate-stack allowance in its pthread stack
request. Each binder secondary stack has a 10 KiB initial chunk, with record
overhead included in the symbol sizes above. The observation process reported
an 8 MiB soft stack limit and an unlimited hard limit. Main's `.spark` was
1,019 bytes in each case, and the longest application entity name was 35
characters. The source and report sizes are measurements of these fixtures.
The runtime defaults and object sizes provide inputs to capacity analysis.
[Representation, binder, and report records](records.json)

Each bounded observation sampled 20 times and saw one environment thread plus
one thread per worker. Pair, Single, and Shared were alive at the deadline for
about 1.025 s, 1.011 s, and 1.021 s respectively, including sampling and
shutdown. The observer sent SIGTERM to the process group and obtained status
`-15` with empty stdout and stderr in each case. It recorded the executable
path, while the hash in this packet was collected afterward. The path matches
the managed link output and the current file's modification time precedes the
observation record. [Observer](../ravenscar-feasibility-421-20261122/observe.py) ·
[Detailed results](records.json)

## Independent report review

The independent `reports418` session reviewed the three source fixtures and
their original producer records. GPT-6.3 Astra at Max effort was selected for
that reviewer. Runtime confirmation of the selected settings and review elapsed time,
tokens, and cost were unavailable. Managed and launcher durations for the native experiments are
in the [run records](records.json). The retained diagnostic was replayed
against those inputs with the same [output](review-checks.txt).

- Both application reports reached `PROGRESS_PROOF` with `STOP_REASON_NONE`,
  empty skip/assume lists, and zero flow and warning records. The null Main has
  one empty Effects claim and no acquisition or proof record. The package and
  singleton each have one empty AoRTE claim, and each guarded procedure has
  empty Effects and AoRTE claims. Resolve numeric IDs by owner within each
  report. Each worker's Effects claim depends on its own target's Effects, and
  its AoRTE claim depends on that same target's Effects and AoRTE. Shared has
  separate claim and acquisition records for each worker even with one target.
- The application ALIs identify each task instance with count 1, its `TK`
  owner, its exact direct target, and its lock on the default-priority
  singleton. Main, package elaboration, and the protected procedures have
  zero-target direct rows. The task scope references in Main's ALI are distinct
  from call rows. Check exact owner-to-target relations, including in both ALI
  copies. A swapped worker or a copied worker proof pair can preserve counts.
- Every worker contributes one `VC_CEILING_PRIORITY_PROTOCOL` naming the
  singleton and one `VC_TASK_TERMINATION` reporting “nontermination of task
  proved,” both at its original task declaration. Each operation contributes
  its own `VC_RANGE_CHECK` at the guarded update expression. The physical
  `check_*` and primary locations agree, with matching SARIF logical owners and
  pass results. The worker Why task-body postcondition and annotated ceiling
  assertion carry the corresponding origins and the Why call resolves to the
  selected protected procedure. Why annotation numbers and `.spark` message IDs
  are independent. [Diagnostic](review.py) · [Resolved owners and checks](review-checks.txt)

The fixed fixtures establish these producer shapes. Tests of generalized source
forms and mutation coverage, including altered ALI pairs and transplanted task
checks, belong to the report-audit increment [#550](https://github.com/berkeleynerd/silver/issues/550).
Full admitted-domain safety, proof discharge, and original-source
correspondence are required for delivery. The observations cover finite time on
one unprivileged Linux CPU. Fairness, enforced ceilings, deadlines, stack
high-water use, broader task forms, and macOS behavior require independent
arguments or evidence within their respective scope.

## Check retained evidence or reproduce

The primary checkout retains the full managed `events.jsonl`, `native.log`,
and proof `exploratory-evidence/` in
`.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/<run-id>/`. The original
launcher records and probe workspaces are under
`tmp/task-coordination-418/probes/`. Each case has its raw `observation.json`,
`out/obj/native/` binder and ALIs, and
`out/obj/explore/application/gnatprove/` proof ALIs, Why, and representation
reports. The packet keeps the exact fixtures, hashes, and compact results.

Run these read-only checks from the feature checkout, with `primary` set to the
primary Silver checkout that holds the retained workspaces and journal.

```sh
packet=docs/evidence/static-tasks-547-20261215
PYTHONDONTWRITEBYTECODE=1 taskset -c 1 python3 "$packet/check.py" "$primary"
PYTHONDONTWRITEBYTECODE=1 taskset -c 1 python3 "$packet/review.py" \
  "$primary/tmp/task-coordination-418/probes"
```

For a fresh producer experiment, use a matching installed Linux checkout and
an unused output directory. Select affinity from the guest's allowed mask and
coordinate its worker share with any concurrent managed runs. The launcher
prepares the exact packet files and verifies the copied support sources. It
uses `dev.py tool` to prove and build, then pins the observer and executable to
the first CPU of the assigned set. The original four-worker commands can be
recreated on this host as follows.

```sh
PYTHONDONTWRITEBYTECODE=1 taskset -c 0-3 python3 "$packet/reproduce.py" "$installed" "$new_probe_root" \
  --jobs 4 --resource-reason "host's eight-CPU allocation and assigned worker share"
PYTHONDONTWRITEBYTECODE=1 taskset -c 1 python3 "$packet/review.py" "$new_probe_root"
```
