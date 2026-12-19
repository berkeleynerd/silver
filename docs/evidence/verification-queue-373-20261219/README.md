# When should Silver start the next verification?

**Start when compatible work and resources are ready.** Five Linux deliveries
show long waits for final results, but give no estimate of how much ready work
could use those hours. [#670](https://github.com/berkeleynerd/silver/issues/670)
will test that question against the existing practice of sharing a final
checkpoint. The [pilot plan](../../proof-iteration-efficiency.md#verification-queue-pilot--2026-12-19)
preserves the eight-CPU ceiling and the existing assurance requirements.

## What the journals show

Run `python3 -B docs/evidence/verification-queue-373-20261219/replay.py` from
the repository root. The [offline replay](replay.py) reads 512 distinct
entries, matches each successful full compiler run to the delivery's
`native-full-inventory.json` and checks the two failure receipts. It starts
no proof jobs. The sample covers the original #419 delivery only,
excluding repair #584.

| Delivery journal | Entries | Full native starts | Final workers | Finish gap | Gap within final run |
| --- | ---: | ---: | ---: | ---: | ---: |
| [#418](../static-tasks-547-20261215/delivery/runs.json) | 120 | 3 | 8 | 5:29:22 | 0:23:10 |
| [#419](../protected-entries-570-20261216/delivery/runs.json) | 85 | 1 | 4 | 4:41:59 | 4:41:59 |
| [#420](../periodic-workers-586-20261217/delivery/runs.json) | 102 | 2 | 3 | 6:52:40 | 6:52:40 |
| [#421](../integrated-mailbox-602-20261218/delivery/mailbox-runs.json) | 56 | 1 | 6 | 0:35:42 | 0:35:42 |
| [#615](../scalar-workers-619-20261218/delivery/scalar-runs.json) | 149 | 1 | 5 | 10:20:48 | 10:20:48 |

In all five deliveries the last dated finish was the full native compiler
proof. The gap from the last other dated finish had a median of **5h 29m 22s**.
The last column counts only the portion during the successful run. Times
are rounded to seconds. An interrupted native run in [#418](../static-tasks-547-20261215/delivery/README.md#native-compiler)
and a tool probe in #421 have no recorded finish. No duration was imputed.
The journals do not measure host idleness, availability of another owner or
time to independent acceptance. Successive deliveries have disjoint dated
runs and all eight full starts are more than five hours apart. Start times
alone cannot tell us when a candidate first became eligible.

Two failed full runs took **20h 28m** combined. Their timestamp spans sum
to 20:28:09 and the managed durations to 20:28:08. Both left the
`Read_Form` postcondition unproved. The [#418 diagnosis](../static-tasks-547-20261215/delivery/read-form-diagnosis.md)
and [#420 diagnosis](../periodic-workers-586-20261217/delivery/read-form-diagnosis.md)
identify different split goals. The [second repair](../periodic-workers-586-20261217/delivery/focused.md#read_form-repair)
passed. The runs also discharged other obligations. The duration measures
whole attempts and cannot be attributed to one goal or counted as savings.

## Would a five-hour timer have helped?

The [scalar worker delivery](../scalar-workers-619-20261218/delivery/README.md#delivery-scope)
already shared a checkpoint. Use the last dated success for each of three
increments as a rough timing proxy. #618 finished at 23:45:45 UTC on
December 18, #617 at 02:52:17 and #619 at 05:29:39 on December 19, 2026
(times shown to whole seconds). The actual full proof began 87 seconds
after the last marker. With five-hour ticks starting at the first marker,
the 04:45 tick would miss #619. Keeping the group intact until 09:45
would delay the start by **4h 14m 39s**. A different timer phase changes
the delay. These markers establish neither readiness nor the cost of
running the increments separately.

## How much preparation might fit?

For sensitivity only, suppose each final run using fewer than eight workers
had two hours of divisible, independent preparation ready at the start of
its measured gap, using one free CPU sequentially. Capping each of those
four windows at two hours gives 6h 35m 42s of overlap. Charging 30 minutes
per window for coordination and rework leaves 4h 35m 42s in this example.
The journals cannot establish those assumptions, memory headroom or any
reduction in delivery time. With no eligible work there is no overlap
benefit, and invalidation or contention could make the queue slower.
