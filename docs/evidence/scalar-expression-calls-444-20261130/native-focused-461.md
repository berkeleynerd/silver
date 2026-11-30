# Scalar operators: native focused evidence

Linux x86_64. The build and behavior evidence for the grouping repair is in `native-depth-evidence.md`. These records use the canonical whole-unit or whole-subprogram runner, the compiler's final solver policy and 60-second per-prover option. Their events, retained reports and `focused-evidence` directories are under `.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/`. The successful reports below completed proof analysis and their skip-flow, skip-proof and assume lists are empty.

| Run | Scope | Workers | Owned entities | Flow | Proof | Seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `20261130T151016-ebb3beb768e7` | Whole `Silver_Scalar_Expressions` | 6 | 33 | 63 | 433 | 115.79 |
| `20261130T151300-1573ebe766d9` | Whole `Silver_Scalars` | 6 | 29 | 28 | 17 | 10.00 |
| `20261130T151412-fc972e6349ec` | `Silver_Output_Profile.Work_Tail` | 5 | 1 | 2 | 43 | 32.75 |
| `20261130T151540-2c1e8cf3bfe3` | `Silver_Output_Profile.Within_Work_Budget` | 5 | 1 | 2 | 90 | 73.79 |
| `20261130T151657-4878a643b640` | `Silver_Output_Profile.Charge_Unit` | 5 | 1 | 8 | 29 | 32.23 |
| `20261130T151732-9bfc9e44f404` | `Silver_Library_Reports.Record_Policy` | 5 | 1 | 2 | 145 | 286.94 |
| `20261130T152222-4747113c9082` | `Silver_Library_Reports.Record_OK` | 5 | 1 | 2 | 155 | 322.44 |
| `20261130T152748-3555100eda44` | `Silver_Library_Reports.Raw_Record_Policy` | 5 | 1 | 2 | 1 | 24.68 |
| `20261130T152815-7b5011989ba6` | `Silver_Library_Reports.Mixed_Record_Congruence` | 5 | 1 | 1 | 104 | 750.14 |

The source basis for these successes is `9cfb5a9553`. The parser unit marks all new precedence readers, the step functions, both recursive tail models, and all grouped-opening and closing helpers as `all`. Its reports include termination, precondition, postcondition, bounds and loop checks. The scalar unit marks `Silver_Scalars.Absolute` as `all`. GNATprove reports an individual termination flow check on `Absolute`; the unit's 17 proof records cover the whole scalar unit. Mathematical interval interpretation and concrete result semantics are covered by the Lean work.

The first parser unit attempt `20261130T150211-2f78791897a8` on `4164fc9cb6` recorded 63 flow and 429 proof checks, with `VC_ASSERT` at `silver_scalar_expressions.adb:574:38` and `:678:38` unproved. The generated SMT showed a one-step model equation at the initial cursor, while assertion-only calls at the arbitrary loop cursor supplied the function guard. `9cfb5a9553` creates ordinary Static ghost calls at the current cursors of `Read_Tail` and `Read_Closed_Groups`, following the existing `Body_Tail` proof strategy. The first successful row checks both model equations and their executable loops over the complete declared domains. The failed run also has a managed diagnostic with this evidence and next check.

Native runs initially used CPUs 0–5 with the Lean worker share on CPUs 6–7. Starting with `Work_Tail`, native used 0–4, reserving the remaining capacity for Lean and the lead's separate design review. Each managed run reports automatic worker allocation within its enforced affinity.

The lead scheduled five unchanged caller checks against the final shared-reader contracts before integrated validation. These are the two scalar callers `Read_Scalar_In_Flow` and `Read_Counted_Bound` plus the budget consumers `Form_Result`, `Read_Form` and `Analyze_Application`. They have no fresh focused #461 result in this packet. Complete output-profile and report-unit coverage and integrated assurance also remain separate.

The serial coordinator was stopped after the four policy helpers to release the native workspace and CPUs to the lead for the catalogue, build and application tests. Its attempted next child spawn was prevented before any command or managed run began. All nine managed scopes in the table finished successfully.
