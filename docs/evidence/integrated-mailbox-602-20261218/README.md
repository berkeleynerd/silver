# Integrated mailbox on Linux x86-64

[Verified Silver delivery](delivery/README.md) ·
[Runtime paths and assumptions](runtime.md) · [Capacity](capacity.md) ·
[Source and execution](../../periodic-workers.md#waiting-consumer)

These [#602](https://github.com/berkeleynerd/silver/issues/602) probes
combine the protected action bodies, consumer and Main from the
[mailbox](../../../samples/static_task_mailbox/) with the absolute delay
loop from the [periodic worker](../../../samples/periodic_worker/).
They test the pinned tools before admission and integration in Silver.

Each probe has 1,388 bytes across the three original units. The task
declarations and completions are reversed together for the second probe.
Each proof used the production application switches, including a single
worker, the pinned image adapter, the original runtime bodies and the
same configuration file as build and bind. The file selects Jorvik,
the seven additional restrictions and sequential partition elaboration.
The compiler proof has its own resource policy.

| First task | Managed GNATprove run | Managed build and bind |
| --- | --- | --- |
| Producer | `20261218T123222-c2880dc08e15` | `20261218T123317-92ca3cbccf0c` |
| Consumer | `20261218T123052-4776bf3a580c` | `20261218T123158-e03faed781bc` |

Both runs passed 19 flow and 57 proof checks across six units. The
package had six covered entities, five external clock identities, ten
claims and 21 dependencies. It had four task declaration checks, five
timed range checks and one scalar range check in the entry. The worker
calling the procedure owns the five timed sites and all 15 external
references. The loop in its Why work order is numbered by task order.
Both phases of each indexed ALI matched byte for byte. They show the
object, both task instances and clock in the synchronization set, one
entry caller, and no entry call by the producer.

Both binaries stayed alive silently for one second on one allowed CPU
with the 64 MiB stack limit. The [observer](../ravenscar-feasibility-421-20261122/observe.py)
then terminated and reaped each process. This establishes neither delivery
of a value nor a timing guarantee. Startup attempts before the compiler
build encountered a shared toolchain lease and an unavailable image
adapter. Building the compiler and serializing the probes resolved both.

[Records](records.json) names inputs, logs, observations and original
reports by SHA-256 of their uncompressed bytes. The [test reader](../../../tests/mailbox_fixtures.py)
checks each digest on replay. The receipt of a tool probe is separate
from validation of the integrated Silver compiler.
