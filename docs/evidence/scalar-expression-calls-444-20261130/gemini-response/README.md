# Gemini response validation

The [response](../../../reviews/review-c266f90cd0-gemini-response.md) identifies
the findings, approved repair and required final checkpoint. This packet is
in progress; it does not establish completion of F1.

## Native applicability — December 3, 22:18 UTC

`native-input-applicability.json.gz` compares the 154 tracked inputs of successful
native run `20261202T150232-bff294c5404c` with both HEAD `1648bb500a` and current
worktree bytes, and rehashes all 12 selected tool binaries. All match. The earlier
checkout-local prepared-input reconciliation remains in
`../native-terminal-20261203/final-delivery-input-comparison.json.gz`.
This comparison reuses the existing compiler proof; it is not a new proof run.
Recheck applicability at the final repaired snapshot.

## Five new regression cases — December 3, 22:16 UTC

Managed run `20261203T221650-6c42c5a91313` executed all five new identities on
test commit `1648bb500a`. The three full compilation fixtures and two admission
control methods all returned `ok` in 27.426 seconds. The wrapper then failed
because proof inputs captured by the managed run changed during the concurrent
proof repair. **The run remains failed development evidence.** Rerun the five
identities together with affected proof tests on stable repaired inputs.

The invocation set the Linux soft stack to 16 MiB and reserved one worker.
The lead directly observed parent PID 1116089 with a 16,777,216-byte soft stack,
CPU affinity 0 and one thread. No descendant snapshot was retained by the lead;
the managed reservation/affinity record and inherited process settings are
separate evidence. The unchanged package/local/concat fixtures passed their
required report auditing, compilation and executable-result assertions.

The compressed `events.jsonl` and `native.log` files are byte copies of the
managed run's records, retaining the terminal input-change failure.
