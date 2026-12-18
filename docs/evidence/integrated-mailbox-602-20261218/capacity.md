# Periodic mailbox capacity on Linux x86-64

[Issue #602](https://github.com/berkeleynerd/silver/issues/602) ·
[Runtime paths](runtime.md) · [Probe inventory](runtime.json) ·
[Original reports and inputs](records.json)

The combined form at `7da4ab194d` fits the existing application report
buffer. Its projected allowance is **87,746,735 bytes per report** under
the [pinned producer assumptions](../../report-capacity.md#retained-data-envelope).
Repetition adds no tasks, entry slots, deadline list, proof sites or
author storage. Stack sufficiency and resources for the tools and raw
files remain environmental requirements.

## Original sources and ownership

The [bundle](../../../src/silver_application_units.ads) packs three
original files into one `S = 4096` byte pool. Main depends on the
package specification. The body depends on that specification and
`Ada.Real_Time`. There is no second application package. Each worker
calls one distinct operation on the same object. The actions are parameterless,
call-free and checked on the full declared cell domains. Main executes
only `null`. There is no application output or argument access.

[Inspect_Tasks and Charge_Unit](../../../src/silver_output_profile.adb)
share one 63-operator budget. The time guard consumes two subtractions
and the update one addition, leaving at most 60 charges elsewhere.
Comparisons and the private Boolean barrier add none. In each probe
the specification, body and Main take 279, 1,015 and 94 bytes, totaling
1,388. The entry's guarded decrement brings the sample to four charges.

Let D count private fields and L initialized scalar locals across both
actions. Each needs at least the 13 bytes of `A:Integer:=0;` since
neither an exported subtype nor an abbreviated type mark is available.
Thus `1 ≤ D ≤ D + L ≤ floor(S / 13) = 315`. This includes the Boolean
barrier cell. The [package pools](../../../src/silver_package_bindings.ads)
supply 585 state and 128 routine positions. Of the two
[worker records](../../../src/silver_static_tasks.ads), just the procedure
caller has a positive period and five original time sites. Matching
declarations and bodies can place it in either slot.

For identifier byte lengths P (package), O (object), A and B (operation
names), and T and V (task names), count all openings and endings, the
with-name, declarations and two written calls. Keep the [128 disjoint
keyword and pragma bytes](../../protected-objects-report-capacity.md#source-derived-inventories).

```text
128 + 5P + 6O + 4(A + B) + 3(T + V) ≤ 4096
P + O ≤ 793     P + O + max(A,B) ≤ 992     P + max(T,V) ≤ 1322
```

The original names fit their comparison buffers. Counting tabs to the
next eight-column stop gives at most 32,769 for a column and 4,097 for
a line, within the five-digit coordinate scan. The
[private filenames and path calculation](../periodic-workers-586-20261217/capacity.md#ali-records-and-paths)
still applies. A 64-byte maximum stem gives at most 70 bytes per indexed
ALI component and 72 per SPARK report. The standard workspace prefix
of at most 3,189 bytes plus the 92-byte phase-one ALI suffix fits
4,096 bytes. The same Why filename shortening applies to either worker
and the entry. Usable author paths, distinct artifacts and stable
workspace contents are required.

## Execution storage

The [two-worker stack derivation](../static-tasks-547-20261215/capacity.md#binder-and-worker-resources)
and [general entry layout](../protected-entries-570-20261216/repair584/README.md#storage-and-environment)
apply together. Each native package ALI reports `T 2 2`. In both
binaries the ELF symbol sizes agree with the following layout. The
producer's data representation reports also give eight-byte alignment
and the same object and worker sizes in bits.

| Resource | Bound or observed size on the selected GNAT 16.1 ABI |
| --- | --- |
| Two worker primary stack requests | Binder default −1 selects 2,097,152 bytes. Thread creation adds 32,768 bytes for the alternate stack, giving 2,129,920 per worker and **4,259,840 bytes** together. See 20390–203ab and 89e0–89ec in the [probe images](runtime.md#linked-paths). |
| Three initial secondary stacks | Two workers and the environment use three 10,240-byte payloads. The binder array occupies **30,960 bytes** including overhead. Growth is possible. |
| Worker objects | Each record with its task control block occupies 3,504 bytes, 7,008 together. Each task image has a fixed 256-byte limit. |
| Singleton and service | The [protection record](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tpoben.ads) includes one two-link queue. Allow 208 bytes plus eight per private scalar with padding, at most **2,728 bytes**. Both samples have a 216-byte object, a 16-byte entry table and a separate 24-byte finalization node. |
| Action locals | Allow `8L` bytes for the scalar payload with padding. The combined private and local scalar allowance is at most 2,520 bytes, assuming 32-bit Integer, Boolean no larger than Integer and alignment up to eight. |
| Clock and wait | Only the producer retains a period and a deadline, two 64-bit values totaling 16 bytes. The runtime Tick symbol occupies eight. Four Duration locals and one timespec in [Timed_Delay](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tpopmo.adb) account for 48 bytes of value payload. |

The consumer can have one entry call outstanding. Its previous call
must have left the queue before another can be made. It reuses the
first call record in its control block and a fixed
[communication block](../../../references/gnat/16.1/gcc/ada/libgnarl/s-tpobop.ads)
with no author argument payload. The producer can have one delay or
one protected call outstanding while the consumer is queued. Service
runs at most one entry body after the procedure body under the same
acquisition. Either worker stack must accommodate the entry action.
No application lock is nested. These are bounds on selected objects,
requests and values. They exclude full frame demand, guards, TLS,
signals, environment stack and other OS and runtime allocations. The
observed 64 MiB process stack limit does not size the worker stacks.
Successful creation of three threads and adequate storage throughout
are premises.

### Deadline count

Use mathematical nanoseconds with `U = 2^63 − 1`,
`M = 15811200 × 10^9`, `H = U − M = 9207560836854775807` and
`p = period_ms × 10^6`. The positive 32-bit period gives
`10^6 ≤ p ≤ 2147483647000000 < M`. The [guard](../../../proof/Silver/PeriodicTime.lean)
allows exactly `Next ≤ H − p`. For every positive representable
span, `H − p ≥ −M ≥ −2^63`. Each new target strictly increases
and cannot exceed H. Equality at `H − p` reaches H. The producer
never resets the target to the wake time.

For origin s the [submission count](../../../proof/Silver/PeriodicHistory.lean)
is at most `floor(max(0, H − s) / p)`. This is at most
18,430,932,873,709 over the full signed domain and 9,207,560,836,854
for nonnegative Linux origins. Neither difference nor count is computed
in the application. A false guard leaves the producer repeating the
test indefinitely, potentially consuming a CPU. A peer can still act
on an open barrier. A queued peer at exhaustion can remain blocked
forever. There is no corresponding general bound on consumer visits,
since an entry body can leave its barrier open. The state size is
independent of all visit counts.

## Report ownership and storage

The [two-worker allowance](../static-tasks-547-20261215/capacity.md#projected-report-calculation)
covers both actions, all scalar and statement sites, one receiver, both
workers, four declaration checks and seven scopes including Main.
[Replacing one action by an entry](../protected-entries-570-20261216/README.md#storage-and-execution)
uses the existing scalar and flow allowances. Its barrier reads a
declared Boolean with no conversion, arithmetic, extra variable or
call. Implicit queued service adds no written caller or duplicate body
analysis. There is no positive proof row for eventual service.

The six covered package owners are the package, singleton, procedure,
entry and two workers. Each worker supplies one ceiling and one
nontermination check. The [native reader](../../../src/silver_library_reports.adb)
now has nine worker witness positions, four for the declarations and
five for the timed caller's original body sites. Both constructor dots,
both minus signs and the plus sign require distinct range checks.
The five external time identities add dependencies only. Each ordinal
still fits the [existing entity sets](../periodic-workers-586-20261217/capacity.md#owners-claims-and-dependencies).
Main uses a separate one-owner report.

| Package claim owners | Maximum claims | Dependency tokens |
| --- | ---: | ---: |
| Package and singleton, one AoRTE each | 2 | 0 |
| Procedure and entry, AoRTE and Effects each | 4 | 0 |
| Producer, Effects and AoRTE for its action and five time operations | 2 | 6 + 12 |
| Consumer, Effects and AoRTE for its entry alone | 2 | 1 + 2 |
| **Package total** | **10** | **21** |

A classified action advisory can remove that action's own Effects
claim without removing its caller's dependencies. Main has one Effects
claim with no dependencies. The two subtraction sites use the same
overload. Only one worker has time dependencies. Thus the
[time additions](../periodic-workers-586-20261217/capacity.md#projected-report-calculation)
apply **once** to the full two-worker allowance. Those additions already
charge `Period`, `Next` and `Clock_Time` in every scope, with four
flow records per variable. Keep the maximum private stem `f = 64`.

| Per projected application report | Bytes |
| --- | ---: |
| Two workers and two scalar actions | 86,946,959 |
| Five body proofs, `5 × (2048 + 2f)` | 10,880 |
| Five external identities, `5 × 512` | 2,560 |
| Additional references, `15 × 96` | 1,440 |
| Variable flow, `3 × 7 × 4 × (1024 + 2f + 2S)` | 784,896 |
| **Total** | **87,746,735** |

Package and Main reuse the [static buffer](../../../src/silver_report_storage.ads)
in sequence. The [268,435,456-byte limit](../../../src/silver_library_reports.ads)
leaves 180,688,721 bytes. The six [support snapshots](../../../src/silver_libraries.ads)
have 16,384 bytes each. Their four reports reuse a separate 262,144-byte
buffer. Allowing that full buffer for each gives
`2 × 87746735 + 4 × 262144 = 176542046` projected bytes over all six reports.

### Probe measurements

For each ASCII report the byte calculation matched the parsed
`check_tree` values directly inside top-level flow and proof records
and replaced each original value span with `{}`, preserving whitespace
and all other bytes. Both orders had the same sizes and counts.
Their [individual hashes](records.json) identify distinct reports.

| Report | Raw bytes | Projected bytes | Flow | Proof |
| --- | ---: | ---: | ---: | ---: |
| Package | 19,342 | 16,587 | 0 | 10 |
| Main | 1,019 | 1,019 | 0 | 0 |
| Arguments | 25,452 | 19,212 | 7 | 11 |
| IO | 56,624 | 33,567 | 12 | 36 |
| Output libc | 1,715 | 1,715 | 0 | 0 |
| Runtime | 1,692 | 1,692 | 0 | 0 |
| **Total per order** | **105,844** | **73,792** | **19** | **57** |

The package includes one entry range check besides the nine worker
checks. Maximum observed nesting was seven. The [projection](../../../src/silver_report_projection.adb)
checks the 64-container limit even inside discarded values.
[Unbounded prover reason strings](../../report-capacity.md#why-a-larger-raw-buffer-was-insufficient)
can occur inside a tree. Storage, memory and time for complete raw
reports, Why work orders and sessions, SARIF, logs, the independent
checker and native tools require separate provision.

### ALI streams

The [reader](../../../src/silver_static_task_evidence.adb) compares two
streams per unit and reads units sequentially. The graph retains one
default-priority object, two task instances, two locking edges and
one queue identity. The periodic set has 18 Boolean slots. This
package uses 17, replacing the three-object synchronization row by
a four-object row containing both workers, the singleton and the
clock. Main uses just the empty unit proof-dependency slot from this set.

Each worker's instance, calls, proof dependencies, locking and globals
rows occur in that order. Counting `GG`, the producer widths are
5, 10, 5, 5 and 39 fields. The consumer widths are 5, 5, 4, 5 and
38. Only the producer has `Clock_Time` input. Only the consumer has
`ENTRY_CALLS 1`. Both write only the singleton. The callable spelling
uses `p__oT__b` and the queue uses `p__o__b`. The queue metadata
operand zero is independent of the partition limit one.

The name inequalities give at most 997 bytes per callable, 996 per
queue and 1,326 per task type, below 4,112 per word. A long word
cannot match its saved prefix. The counter saturates at 40 fields.
The entry scanner still receives every word from the sixth onward,
including the tail of the observed 56-field package globals row.
The 40 words, saved kind and target and three release words together
contain `45 × 4112 = 185040` character bytes. Flags, lengths,
alignment, constructed comparison names, paths and other frames
require additional space. The changed reader has its own frame
requirements. The [earlier object measurement](../periodic-workers-586-20261217/capacity.md#ali-records-and-paths)
does not measure this revision.
