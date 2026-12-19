# Two declaration orders on Linux x86-64

[Delivery](README.md) · [Original units](../records.json) · [Production evidence](integrated-products.json) · [Runtime analysis](../../../scalar-worker-runtime.md#silver-product-comparison)

The compiler built in `20261219T014302-9d45cb16eed3` ran on both orders
at `ca2928d74ecdef38e07fa70d57238d3f7bbb7e51`. The managed check
`20261219T022510-9ed54618a8e8` used CPU 6, one worker and a 65,536 KiB
stack. Its journal records 45.2 seconds. The application proof and
build ran through Silver. The retained [probe records](../README.md)
provide separate comparison inputs.

| First declaration | Flow | Proof | Why3 goals | Executable SHA-256 |
| --- | ---: | ---: | ---: | --- |
| Feeder | 23 | 52 | 174 | `fa27ec9063f72f54968e1e146efe7a3964d13c39b0d571a13268c7a22ff05338` |
| Worker | 23 | 52 | 174 | `c7bec39f1e0294599ce8005cc408313509162fae0f59db79d0b189655458c5b0` |

The comparison rechecked all 52 distinct replay blobs. Each order preserved
the exact source bytes of its three original units and the two ALI phases
agreed on Main and the package. The six units include the fixed libraries
and imports. Every Why3 goal in the application sessions was marked proved.
The report counts include three initialization witnesses and one termination
witness in each order. The Why3 count includes intermediate goals and
overlaps the SPARK results.

For each order, the Main and package application objects and binder
specification matched the reviewed probe. The binder body matched after
substituting the object and library paths. The first whole-text comparison
had failed because the link paths changed displacements. The
[image comparison](../../scalar-worker-runtime-616-20261218/compare.py)
accounts for the 537 calls and 69 jumps documented in the runtime analysis.
The repaired compiler produced the same executable digests as the previous
production builds for their respective orders.

Both applications were still running at the one-second observation,
had three Linux threads and produced no standard output or error. An
external SIGTERM stopped each. This observation checks startup and silence.
The [execution argument](../../../../proof/Silver/ScalarWorkerExample.lean)
covers the example's internal state transitions. No fairness or eventual
service follows from either observation.
