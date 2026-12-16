# Prerequisites for the complete Linux proofs

## Compiler

The ten selections below used the final compiler policy. The
[earlier inventory](native-inventory.md) details dependency checks, source
identity and complete helper coverage as of 03:42 UTC. The library report selection
finished successfully at 04:51:59 UTC on December 15. It resolves the
pending row in that inventory. Counts describe each selected scope.
They must not be added to the full result.

| Selection | Managed run | Entities | Flow | Proof | Workers | Seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `silver_static_tasks.adb` | `20261215T014004-13b4fb56a40c` | 10 | 25 | 67 | 4 | 51.168 |
| `silver_output_profile.adb:11704` | `20261215T014553-a70d44056061` | 1 | 4 | 18 | 4 | 46.509 |
| `silver_output_profile.ads:168` | `20261215T015638-7fbe3d940b98` | 1 | 6 | 33 | 4 | 247.225 |
| `silver_static_task_reports.adb` | `20261215T020549-7450bf9c0572` | 8 | 14 | 26 | 2 | 22.328 |
| `silver_application_report_metadata.ads` | `20261215T020646-fc7f7abbd4fe` | 27 | 52 | 107 | 2 | 41.837 |
| `silver_static_task_evidence.adb` | `20261215T021305-212462bfa9ab` | 13 | 35 | 69 | 4 | 48.078 |
| `silver.adb` | `20261215T022308-f2f26db4ab74` | 16 | 46 | 233 | 4 | 1,117.082 |
| `silver_catalogue.adb` | `20261215T025017-41954d2f578f` | 8 | 6 | 27 | 4 | 76.809 |
| `silver_library_reports.adb` | `20261215T020744-7518ff317c36` | 326 | 442 | 4172 | 2 | 9,845.657 |
| `silver_output_profile.adb:9697` | `20261215T140027-8e63a6c3d15d` | 1 | 2 | 15 | 8 | 312.356 |

The [focused results](focused-verified.json) include report digests,
SARIF counts, solver groups, times and allocations. All selected entities
were in mode `all`. Individual solver attempts could fail. Every group
required a valid answer. Report records can include information about
other declarations in the enclosing unit.

The [report unit inventory](focused-report-entities.json) distinguishes
overloads by source position. Its 4,614 checks include the worker witness
count bound, required Effects equivalence, the raw and string mixed
postconditions, dependency updates, recursion variants, invariants and the
affected projection and application callers. There were 5,400 SARIF
records in that selection. The unchanged `Task_Main` text
(lines 11704–11726 including indentation, excluding the final newline)
hashes to
`e2ca83d5bfa55dfb320d5cd9f1e88ff2ec8e0e207f36dda3ad037cef97368717`.
The same file changed in `Inspect_Tasks` and later in `Read_Form`, both
checked separately.
The catalogue body and driver, and the ALI unit and metadata selectors,
have separate entries because those runs used different snapshots.

## Repair of the form reader

After the [timeout and reproduction](read-form-diagnosis.md), the
[repair](https://github.com/berkeleynerd/silver/commit/337427a7f0e26aa8cf12694a4d8516839cdc107c)
directly relates the remaining scan to the specified result. The old
Static loop invariant equated the initial and remaining scans. The
executable loop, both guards, the variant and the postcondition stayed
the same. The reviewed token sequence and the generated certificate
changed with lines 9713–9714. The complete helper check ran on the
edited Ada body before the commit. Its SHA-256 matches the committed
file. Both invariants passed initialization and preservation, and Z3
proved the postcondition. The solver reported 24.2257 seconds for that
attempt. The [independent review](repair-proof-review.md) confirmed
a valid Z3 answer in all 115 solver groups.

The helper now has 15 proof checks, down from 16. It calls
`Scan_Suffix` once in the invariant. The precondition on the initial
scan disappeared and the remaining call moved to line 9713. The
postcondition remains at line 9699, column 27. The [site comparison](read-form-reconciliation.json)
uses coordinates, rules, check locations and owners. It records the
net difference in locations, including the precondition at 9714, and
does not establish that the formulas at unchanged locations are identical.

The final full run checked the same 17 helper sites and returned
a valid Z3 result for the postcondition at 9699:27. Its reported
attempt time of 17.3483 seconds may reflect reuse. Compared with the
failed full run, 2,731 of 2,732 native input hashes and all 12 tool
digests matched. Only `src/silver_output_profile.adb` changed.
Across all units, the 23,791 remaining check locations and their
multiplicities matched. There were no new locations.

## Lean

The first integrated focused run `20261215T060304-d030848d53d2` on
`a17fcdb8bf` built `Silver.StaticTaskDelivery` and the audit root.
It covered 2,704 modules including all 48 `Silver.StaticTask*` modules,
with 265,912 declarations audited in 37.461 managed seconds on CPUs
0–3 and 5–7. Seven Lake workers and seven threads per process shared
that mask.

The [repaired run](lean-repair-focused.json) `20261215T140646-b7cccf3d6eaa`
checked `Silver.StaticTaskDelivery`, `Silver.OutputSourceBridge` and
`Silver.ProcedureDirectUsesMeaning` on `337427a7f0`. Its dependencies
included the regenerated body certificate, reviewed output shape,
single-initializer checks, procedure metadata and direct-use source
checks. The build and fresh audit passed for 2,704 modules and 265,912
declarations, including all 48 task modules. The journal recorded
11,569.299 seconds. The runner recorded 11,581.562 seconds including
setup. The 3,133 source inputs and both tool digests matched the
[complete audit](README.md#lean) that followed.

Earlier focused failures remain recorded. The shared policy comparison
exceeded kernel memory when checked in slices. The repair assembled
the fragments and checked the joined source in the kernel. The
[profile token inventory](pin-inventory.md) led to `6544d3b1f6` and
the semantic comparison of the revised reader. ALI repairs separated
row, section and byte arguments. The policy repairs covered both
advisory orders and used the actual references and inventory bounds.

The Main proof hit a reduction timeout. Isolating the guard and reducing
the folded and direct lexer expressions before composing them in
`640ce6333c` passed focused run `20261215T050844-1d4b5938da5b`.
Later integration exposed an ambiguous request type and three file
membership goals. Qualifying the driver request and unfolding the local
job fixed those goals in `607c854655` and `a17fcdb8bf`. No earlier
failed run supplies a successful result for its failed target.
