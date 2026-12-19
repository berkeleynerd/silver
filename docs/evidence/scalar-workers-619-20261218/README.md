# Scalar worker report controls

These Linux x86-64 GNATprove runs exercised the proposed application
directly under the existing Silver application policy and runtime.
They supply replay inputs for [#619](https://github.com/berkeleynerd/silver/issues/619).
Production driver verification is separate.

| Case | Managed proof run | Purpose |
| --- | --- | --- |
| feeder | `20261218T210843-2ab7e12486ca` | Original [worker example](../worker-computation-422-20261218/README.md) |
| worker | `20261218T233522-d3a95f4d1e14` | Reverse declaration and completion order |
| unused | `20261218T233432-8c79b6b4acd0` | Guarded addition in the function and two unused inputs |

[The index](records.json) maps original inputs and selected report
filenames to SHA-256 digests of the uncompressed bytes in `blobs`.
All eleven inputs per case matched the relevant managed run when
collected. The [fixture reader](../../../tests/scalar_worker_fixtures.py)
verifies each digest it consumes. The selected reports retain the
application ALIs from both phases, all application Why work orders,
all six SPARK reports, SARIF and the text totals. Each original set
reconciled to 23 flow and 52 proof checks. The two advisories in the
unused case contribute no proofs.

The two acquisitions of the same protected object produce one locking
row. The worker's direct call set contains three targets, in arbitrary
order. The Why loop must call the entry, ordinary function and publication
procedure in source order, with the two original private variables.
The function can have no separate Why work order when it generates no
checks. It still needs termination evidence, a declaration, safety claim
and both kinds of outgoing reference from the worker. The independent
audit and native report tests exercise losses and changes to this evidence.

See [delivery validation](delivery/README.md) for the complete compiler
and Lean audits and [linked observations](delivery/product.md) for
both production builds.

## Replay counts

The [runtime inventory](../scalar-worker-runtime-616-20261218/records.json)
identifies this index and preserves the digest of the
[original index at 020b54e3c1](https://github.com/berkeleynerd/silver/blob/020b54e3c1/docs/evidence/scalar-workers-619-20261218/records.json).
The original summaries omitted the breakdown of four flow checks in
each case. Replaying the reports with the corrected audit counts one
termination check for the function and three initialization checks
for the entry output and worker locals. All three run IDs, all 52 distinct
input and report payloads, and the overall totals are unchanged.
