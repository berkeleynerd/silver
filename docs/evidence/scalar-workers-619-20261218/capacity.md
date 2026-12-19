# Scalar worker capacity on Linux x86-64

[Runtime and stack calculation](../../scalar-worker-runtime.md#execution-storage-and-work) ·
[Original report controls](README.md) · [Language rules](../../../language.md#scalar-worker-computation)

## Original source and execution

Let S = 4,096 bytes across all three files. Each written arithmetic
operator consumes the same aggregate budget of 63. The task loops
add no arithmetic. The entry returns a full Integer, the helper takes
and returns a full Integer and the publication accepts a full Integer.
These transfers introduce no narrowing. There is one entry caller
and at most one pending call. The two acquisitions of the same object
are separate. Each service performs at most one queued entry action.
The ordinary function executes privately, without recursion or a loop.
No bound on elapsed waiting time or total iterations follows.

The [package pools](../../../src/silver_package_bindings.ads) need four
routine slots of 128, three explicit formal slots of 585 and at most
315 private fields of 585. The [worker table](../../../src/silver_static_tasks.ads)
has two rows, each with nine extra name spans. Only the computing row
uses them. The [source bounds](../../../proof/Silver/ScalarWorkerBound.lean)
relate the spans to the original unit slices. The shortest initialized
scalar declaration here needs 13 bytes. Private fields and initialized
locals across the three actions and the function therefore share a
limit of 315. The two uninitialized worker locals are separate.

For package, object, operation, helper and task identifier lengths
P, O, A₁…A₃, H and T₁…T₂, reserve [128 disjoint fixed bytes](../../protected-objects-report-capacity.md#source-derived-inventories).
The package occurs five times, including Main's context. The object
has four openings and endings and three selectors. Each operation and
the helper occurs in a declaration, completion, ending and call. Each
task has three occurrences.

```text
128 + 5P + 7O + 4(A₁ + A₂ + A₃) + 4H + 3(T₁ + T₂) ≤ 4096
P + O + max(A₁,A₂,A₃) ≤ 992
P + H ≤ 992
P + max(T₁,T₂) ≤ 1322
```

The [external names](../../../proof/Silver/ScalarWorkerPolicyWidths.lean)
fit each 4,112-byte word, including the task and object markers and
separators. The [private stem and path calculation](../periodic-workers-586-20261217/capacity.md#ali-records-and-paths)
uses at most 64 bytes for the physical stem. A line number is at most
4,097 and a column at most 32,769 with tab expansion. Author filenames,
stable and distinct files, adequate storage, the pinned runtime and
sufficient stacks on every thread remain environmental assumptions.

## Report projection

Use the [pinned report envelope](../../report-capacity.md#retained-data-envelope)
and the [two-worker calculation](../static-tasks-547-20261215/capacity.md#projected-report-calculation).
Keep its inherited allowance for all scalar sites, initialized objects,
statement diagnostics, formals, call and declaration names, coverage
and routine metadata. The selected producer analyzes each body once
without inlining or loop unrolling. The entry barrier is a bare
Boolean read. Service introduces no extra written call site. The
application has no external effects or ordinary package state.

* Count **four** written calls, including the ordinary function.
  Charge seven possible output records at each, retaining the
  conservative receiver and external allowances. Each record includes
  two copies of the maximum physical stem, f = 64.
* Keep the full metadata and two declaration proofs for each task.
  The computing task's two locks on one object give one ceiling
  check. It also has one nontermination check. The other worker
  has the same two checks at its own declaration.
* Charge four flow records for each of eight objects in every one of
  nine scopes. These objects are the singleton, two tasks, two private
  locals and three explicit formals. The scopes are the package,
  singleton, three actions, function, two workers and Main. This
  overcounts the ordinary formal allowance and includes initialization
  and unused input diagnostics. Positive records are required for the
  entry output, each private local and termination of the ordinary
  function. Warnings cannot satisfy a positive record.
* The [claim table](../../../proof/Silver/ScalarWorkerPolicy.lean)
  requires eight package-side AoRTE claims. The feeder also has an
  Effects claim. The first and third actions each have an Effects
  claim when free of flow diagnostics. The entry, helper and computing
  worker each have a mandatory flow witness. The feeder references
  one target in Effects and two predicates in AoRTE. The computing
  worker references two predicates for each of its three targets.
  Charge all nine tokens again at 96 bytes apiece. Main owns only
  an Effects claim without dependencies.

| Per projected application report | Bytes |
| --- | ---: |
| Inherited terms, 265,326,519 − 173,107,880 − 6,144 − 6,251,904 | 85,960,591 |
| Call outputs, 4 × 7 × (768 + 2f) | 25,088 |
| Worker metadata, 2 × (65,536 + 4S) | 163,840 |
| Declaration proofs, 4 × (2,048 + 2f + S) | 25,088 |
| Variable flow, 4 × 9 × 8 × (1,024 + 2f + 2S) | 2,691,072 |
| References, 9 × 96 | 864 |
| **Total** | **88,866,543** |

The reusable [application buffer](../../../src/silver_library_reports.ads)
holds 268,435,456 bytes, leaving 179,568,913 bytes. Allowing the
full 262,144 bytes of the separate support buffer for each support
report gives 2 × 88,866,543 + 4 × 262,144 = **178,781,662 bytes**
over the six reports. The projected limit excludes raw proof trees.
Their original size, logs, ALIs, SARIF, session data and prover memory
are separate resource requirements.

The [list selectors](../../../src/silver_library_reports.adb) have
indices 0 through 25 + 128 + 585 = 738. Termination uses 11–138,
initialization 139–723, ceiling 724, worker proofs 725–733,
private initialization 734–735 and action diagnostics 736–738.
The [ALI reader](../../../src/silver_static_task_evidence.adb)
streams each pair of files. The [globals widths](../../../proof/Silver/ScalarWorkerPolicyAli.lean)
are 56 fields at the package root, 39 at Main and the entry,
40 at other routines and 37 or 38 at workers. The 57th slot marks
overflow. Together with two saved tail words, each line record has
59 × 4,112 = 242,608 bytes of word payload plus lengths, flags, tags
and alignment. File length does not grow this table.

## Production observation

Both declaration orders at compiler revision `611deced99` gave the
same sizes and totals in managed run `20261219T003509-aa7abc9aca1c`.
The measurement replaces each top-level flow and proof record's
`check_tree` value with `{}`, preserving every other byte. It checks
those values against the parsed records of the same file.

| Report | Raw bytes | Projected bytes | Flow | Proof |
| --- | ---: | ---: | ---: | ---: |
| Package | 15,502 | 13,974 | 4 | 5 |
| Main | 1,019 | 1,019 | 0 | 0 |
| Arguments | 25,452 | 19,212 | 7 | 11 |
| IO | 56,624 | 33,567 | 12 | 36 |
| Output libc | 1,715 | 1,715 | 0 | 0 |
| Runtime | 1,692 | 1,692 | 0 | 0 |
| **Per order** | **102,004** | **71,179** | **23** | **52** |
