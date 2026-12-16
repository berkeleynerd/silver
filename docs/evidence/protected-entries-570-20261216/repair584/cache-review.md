# Independent review of warm compiler proof for #584

**The full Linux x86-64 audit applies to [the repair](https://github.com/berkeleynerd/silver/commit/d9a37489c5eb2cb34a57b4a814607324b8d492df). I found no cache-related blocker.**
The supplemental session check failed because it assumed that an unchanged
Why3 session could have no fresh work order. GNATprove can reuse an outer
GNATwhy3 reply for a freshly generated order. The [full-run policy](https://github.com/berkeleynerd/silver/blob/d9a37489c5eb2cb34a57b4a814607324b8d492df/development.md#proof-loop-and-validation)
permits that reuse. Correcting the inventory
classification resolves the discrepancy.

## Current evidence

I compared `20261216T202341-4e4ee65c8fe6` at `d9a37489c5` with
[the previous full audit](https://github.com/berkeleynerd/silver/blob/d9a37489c5eb2cb34a57b4a814607324b8d492df/docs/evidence/protected-entries-570-20261216/delivery/native-full-inventory.json)
`20261216T033516-864e3dfe0e15` at `25de3694f3`. I verified both retained
report sets and manifest receipts against the inventories, plus the current
live reports, inputs and tools. Only `src/silver.adb` and
`src/silver_catalogue.adb` changed among 2,734 native inputs. The 12 tool
identities, policy, Alire lock and selected cache match. The current
invocation used six workers, up from four, with `-U`, `-f` and the same
three provers at 60 seconds and 4,000 MiB per prover.

[The runner](https://github.com/berkeleynerd/silver/blob/d9a37489c5eb2cb34a57b4a814607324b8d492df/scripts/proof_provenance.py#L167-L241)
removes previous reports before analysis and binds the new reports to the
current inputs. All 87 live reports have current modification times and
match the retained hashes. The audit covers 85 units and 1,563 entities,
with 2,447 flow and 21,416 proof checks. Every one of the 67,764 recorded
attempt groups includes a valid answer. The 19 individual resource-limit
results leave no group unresolved.

I reproduced the prior/current comparison in `session-summary.json`. For
84 units, resolving entity handles to their records and omitting message
IDs preserves all 2,401 flow and 21,183 proof rows, including proof trees.
The driver has 16 distinct entity names. Its 46 flow and 233 proof sites
match after adding seven to each original line number greater than 222,
including the entity declaration locations. This driver comparison omits
solver trees and statistics only across runs.

## Reconstructing the outer cache keys

Using [the #531 method](https://github.com/berkeleynerd/silver/blob/d9a37489c5eb2cb34a57b4a814607324b8d492df/docs/evidence/protected-objects-508-20261211/integration-review/cache-budget-531.md#how-the-earlier-replies-were-identified),
I reconstructed the wrapper's SHA-1 key from literal `salt`, the exact
current order bytes and concatenated GNATwhy3 arguments including the
decimal entity handle. The [compact results](cache-review-keys.json)
give the exact arguments. For each of the 1,191 fresh orders, I found a
distinct key and checked the reply's entity and every Boolean result.
The multiset of check kind and complete check tree agrees with all 21,416
current proof rows. For the 260 proof rows in the two changed units I also
matched each qualified owner.

| Outer reply modification time | Why3 XML and shapes | Orders | Proof rows |
| --- | --- | ---: | ---: |
| Before previous full run | No session pair | 834 | 15,051 |
| During previous full run | Unchanged | 345 | 6,147 |
| During current full run | Rewritten | 8 | 163 |
| During current full run | New | 4 | 55 |

The failing example `silver_catalogue__bytes` has two matching proof rows
under entity 868 and key `1879af9b1ba275f60dde726879eb6e14e96c0096`.
I checked the 345 unchanged pairs against their prior hashes, the backups
for all eight rewrites against prior hashes and all 357 session paths against
fresh orders. All 37,694 XML goal nodes carry the proved flag, including
intermediate goals. One rewritten pair retained identical bytes.

These observations support warm reuse. File times and matching replies
cannot establish which files GNATprove opened, how many individual solver
processes ran or how long an uncached proof would take. This review covers
the compiler audit. Lean correspondence, application behavior and regression
coverage have their own evidence.

GPT-6.3 Astra Max was selected at dispatch. Runtime confirmation, token
counts and cost were unavailable. The read-only review on CPUs 0–1 took
about 7½ minutes on 2026-12-16 starting at 20:39 UTC. I ran no build,
test or proof. The reviewed run's native tool phase took 882.110 seconds.
