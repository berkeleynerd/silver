# Focused verification of the periodic mailbox

[Delivery](README.md) · [Native receipts](focused-verified.json) ·
[Entity counts](focused-entities.json) · [Input differences](focus-delta.json)

## Native contracts

All five Linux selections passed before the complete audits. Each used
the compiler policy with two workers, 60 seconds and 4,000 MiB per
prover. The 561 flow and 4,551 proof checks below overlap the complete
compiler result.

| Selection | Source revision | Managed run | Entities | Flow | Proof |
| --- | --- | --- | ---: | ---: | ---: |
| `silver_static_tasks.adb` | `4d73657eb3` | `20261218T123357-8b5338b6a4cd` | 16 | 42 | 169 |
| `Inspect_Tasks` at `silver_output_profile.ads:168` | `4d73657eb3` | `20261218T123940-1b5b29c9640d` | 1 | 6 | 34 |
| `silver_static_task_evidence.adb` | `58afa29121` | `20261218T124608-83d4a2a0479e` | 25 | 61 | 115 |
| `silver_library_reports.adb` | `58afa29121` | `20261218T124810-2c7eb2afcb76` | 330 | 446 | 4,206 |
| `silver_catalogue.adb` | `921de1a559` | `20261218T124900-6154175e8362` | 8 | 6 | 27 |

The [reader](../../../../src/silver_static_tasks.adb) detects the time
prefix separately in each completion and checks the resolved protected
operation. Its caller passes the context for the package. The
[ALI reader](../../../../src/silver_static_task_evidence.adb) selects
each worker chain in order. It distinguishes the producer's six direct
targets from the consumer's single entry and checks the clock effects.
The [report reader](../../../../src/silver_library_reports.adb) binds the
declaration witnesses, five timed checks and original claim references
to the selected task. The catalogue check covers the construct emitter.

The receipts identify the selected helpers and their individual
postcondition checks. All selected bodies and specifications match
`d34b71aa4a`. The earlier installations differ in generated paths and
Alire settings. Some checks also predate downstream report and catalogue
edits and the independent Python audit repair. All twelve tool digests
match. The inventory checks the retained SPARK reports, both ends of
diagnostic references, SARIF and recorded policy against each managed
invocation.

Alt-Ergo reached its limit once in `Completions` and five times in
the library reports. Z3 proved every affected goal. CVC5 also proved
both affected `Mixed_Record_Congruence` goals. No focused group lacked a
valid result. Attempts can stop after another prover succeeds.

## Source and execution

The [focused Lean check](lean-focused-verified.json) targeted
[PeriodicDelivery](../../../../proof/Silver/PeriodicDelivery.lean).
Its import closure contained all 34 changed modules. The fresh audit
covered 2,745 modules and 274,045 declarations. The 3,165 input hashes
agree with the complete check. Seventeen source certificate tests passed
in `20261218T130459-a847abd5dd20`.

The first six-method integration run failed on eight mutations of
`EK_FLOW_SCOPE`. These records describe a scope and carry no worker
edge. Commit `b3b1b3ed02` retained four accepted variations and 36
negative ALI controls per order. The same six methods passed in
`20261218T125149-728927273cb4`. The later [native review](independent-native-review.md)
tested the repaired Why identifiers and both claim lists. The
[execution review](independent-execution-review.md) traced both orders
through source resolution, service, exhaustion and discharge.
