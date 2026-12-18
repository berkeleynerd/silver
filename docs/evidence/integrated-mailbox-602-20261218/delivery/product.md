# Compiled periodic mailbox on Linux x86-64

[Receipt](integrated-products.json) · [Original probes](../README.md) ·
[Runtime qualification](../runtime.md) · [Capacity](../capacity.md)

Silver at `d34b71aa4ae70f0bbc3d3b76a5835f05bf783171` verified and built
both original worker orders. Managed build `20261218T130006-0f9528392692`
and product run `20261218T130129-a521c89f72ea` used the same compiler and
Image adapter. The first observation launcher imported tests from its
tool directory and stopped before invoking Silver. Selecting the pinned
worktree explicitly resolved that error.

The first case uses [the sample](../../../../samples/periodic_mailbox/).
The other uses the three consumer-first units retained in the
[original inventory](../records.json). Each contains 1,388 bytes.
In each workspace the source snapshots, six runtime files and
`ravenscar.adc` matched the corresponding tool probe. The generated
project selects the profile file globally and indexes all three units.
Both `check` and `compile` succeeded.

| Each declaration order | Result |
| --- | ---: |
| Application and runtime units | 6 |
| Entities | 23 |
| Flow checks | 19 |
| Proof checks | 57 |
| Why3 sessions | 8 |
| Proved goal nodes, including subdivisions | 179 |

The [audit](../../../../scripts/check_evidence.py) compared each
workspace's own SPARK, ALI, SARIF and Why work orders against the
snapshots. Both passed the [effective application limits](../../../../tests/test_samples.py),
including individual prover attempts. Each application used the
production one-worker policy with 100,000 steps and 1,000 MiB.
The compiler's own proof has a separate policy.

For each order, the compiled package and Main objects and binder
specification were byte-identical to the [direct build](../runtime.md).
Only paths in the final object list comments changed in the binder body.
The executable digests differ. The generated project uses a different
relative library search path. Both products still require only libc
and the dynamic loader as shared libraries. Package imports and the
seven measured object sizes matched the probes.

The comparison used `objdump --no-show-raw-insn -d -j .text` on each
pair of executables. It checked all 59,296 lines per pair after the
section heading. All 606 differences per order moved a procedure linkage
table target down 16 bytes. Each instruction address, mnemonic and target
symbol matched. The [activation, wait and service paths](../runtime.md#linked-paths)
therefore apply to the corresponding integrated build. This comparison
does not generalize the reviewed Linux runtime to other platforms.

On CPU 6 with a 64 MiB shell stack, the [observer](../../../../tests/test_static_task_execution.py)
found both programs still alive with three threads after one second.
It stopped each with SIGTERM, reaped it and confirmed empty standard
output and error. This observation supplies no evidence of a particular
wake time or successful delivery.
