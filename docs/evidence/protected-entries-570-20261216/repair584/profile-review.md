# #584 profile review for #419

**No blocking discrepancy in the candidate configuration.** GNAT 16.1 can
retain all Ada 2022 Ravenscar requirements for this fragment and generate
the general protected-entry path. The literal base profile is Jorvik.
Keep all seven extra restrictions and Sequential in the same compiler-owned
configuration for proof and build. No author-source change, profile
relaxation, Oracle amendment or #422 feature expansion follows.

Reviewed `../lead/revised.adc` (426 bytes, SHA-256
`f4676f87dcc8db927c62a6d9671d4d197224dcf0d61892cfa36c4cc37bbb6f2b`)
against Silver `8ef607ef83ca21f29d977a660ff6bac1a76be192`, Linux x86-64,
GNAT native 16.1.0 and SPARK 16.1. Selected model `gpt-6.3-astra`, Max.
Effective settings and usage were not independently confirmed.
Static review on 2026-12-16 UTC, approximately 19:54 to 20:00. Review
commands ran on CPUs 4–5. I inspected the lead's probes and ran no builds or tests.

## Requirements

* Ada 2022 RM 13.12(8, 13–14) defines profiles by their configuration
  pragmas. Comparing [D.13(5–6.2, 13)](https://github.com/berkeleynerd/silver/blob/8ef607ef83ca21f29d977a660ff6bac1a76be192/references/ada/2022/RM-D-13.html#L50-L140),
  Jorvik already supplies FIFO_Within_Priorities, Ceiling_Locking,
  Detect_Blocking and the shared restrictions. Lines 2–8 add both maxima
  at one, Simple_Barriers, No_Implicit_Heap_Allocations, No_Relative_Delay
  and the two missing No_Dependence clauses. Jorvik's Pure_Barriers also
  holds for the single private Boolean name (D.7(10.11–10.12)).
* Ada.Calendar and Ada.Synchronous_Barriers are full expanded names under
  13.12.1(6–8). GNAT records them at parse time (`par-prag.adb:288–293`)
  and checks unit and parent names (`sem_ch10.adb:3082–3094,3256–3282`).
  The remaining five exclusions come from the profile. The execution-time
  pair and dispatching domains are set in `sem_prag.adb:12617–12668`,
  with asynchronous control and task attributes covered by
  `s-rident.ads:596–623` and `restrict.ads:84–101`. Explicit No_Dependence
  need not emit GNAT's separate NO_CALENDAR flag. No excluded unit occurs in
  the event binder's elaboration list. System.Tasking.Task_Attributes is
  distinct from Ada.Task_Attributes.
* SPARK 16.1 `docs/lrm/source/tasks-and-synchronization.rst:72–81,188–200`
  permits either profile with Sequential and constrains callers for a
  specified bound. The [pinned flow checker](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L6143-L6266)
  combines per-entry zero with global one to enforce one distinct caller.
  This retains the flow check alongside the Silver source proof and ALI census.

## Selection and evidence

Compiler citations refer to [GCC 16.1.0 gcc/ada](https://github.com/gcc-mirror/gcc/tree/releases/gcc-16.1.0/gcc/ada).
The installed `s-rident.ads`, `s-tpobop.adb`, `s-taenca.adb` and
`s-tasini.adb` match that release byte for byte.

* GNAT's named Ravenscar sets No_Entry_Queue. Jorvik omits it
  (`s-rident.ads:518–631`). The integer partition restriction
  Max_Entry_Queue_Length sets its own field (`restrict.adb:1425–1472`).
  Without a per-entry pragma, `sem_util.adb:11070–11102` returns zero.
  [The selector](https://github.com/gcc-mirror/gcc/blob/releases/gcc-16.1.0/gcc/ada/exp_util.adb#L5184-L5255)
  therefore chooses Entries. `exp_ch9.adb:4230–4276` emits a Simple_Call.
  Restricted_Tasking still applies (`s-rident.ads:446–471`,
  `restrict.adb:1081–1112`, `exp_ch9.adb:11693–11714,14309–14317`).
* The general path checks the partition maximum before enqueueing
  (D.7(19.1), `s-tpobop.adb:315–346`). Service removes an open call,
  runs its action and sets Done under the caller lock before signaling
  (`s-tasque.adb:487–521`, `s-tpobop.adb:367–421`, `s-tasini.adb:812–840`).
  The fast path requires a terminal atomic state. The waiting path holds
  the task lock and rechecks after each wake (`s-taskin.ads:264–311,869–877`,
  `s-tpobop.adb:559–610`, `s-taenca.adb:404–423`). The admitted program
  has no abort, requeue, cancellation or asynchronous transfer of control.
* Both lead probe configurations match the reviewed digest. The event
  build and 70-check proof succeeded. The matching phase-one and final
  package ALIs show `RR MAX_ENTRY_QUEUE_LENGTH=1` and
  `EK_MAX_QUEUE_LENGTH protected_example__gate__take 0`.
  `RV MAX_ENTRY_QUEUE_LENGTH=1+` records nonzero usage with unknown exact
  count (`s-rident.ads:225–230,306–311,359–370`). Binder
  `b__main~1.ads:585–598` lists Entries, Operations, Entry_Calls and
  Restricted.Stages. Its body lines 154–174, 197 and 259–270 preserve the
  policies, runtime bound and activation after elaboration. Both two-caller
  application reports reject with CONCURRENT_ACCESS and
  `(Max_Entry_Queue_Length = 1)`.

This covers the specific profile recipe. Qualification still needs the
production driver and correspondence updates, linked-path and forced
early-wake evidence, updated capacity accounting and applicable validation.
