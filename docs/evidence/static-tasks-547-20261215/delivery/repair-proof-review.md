# Independent review of the #418 proof repair for PR #553

**No blocking finding in this delta or the reviewed evidence.** I compared
`337427a7f0e26aa8cf12694a4d8516839cdc107c` with the prior integrated review
target `a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f`. This review covers
the six changed files, the focused native helper evidence and the repaired
Linux Lean checkpoint. Full native qualification, regression evidence and
closing documentation remain separate. This verdict makes no readiness or
merge decision.

## Whole-domain refinement

In `src/silver_output_profile.adb:9697–9722` the only Ada change is the
Static invariant at 9713–9714. The signature has no precondition. The
executable code, positive-position and validity invariant, variant and
postcondition are unchanged. The postcondition compares the full scan
state and both flags to `Form_Result (Source, Form)`.

* Both forms accept the same input domain for analysis, including Strings
  with arbitrary legal bounds. Empty and overlong inputs return the model's
  invalid scan before normalization. The character and budget guards reject
  the same normalized inputs as the model.
* At loop entry those guards make the model exactly the initial suffix.
  One unfolding of the current suffix uses the same `Scan_Step` and token
  as the loop. Position zero gives canonical failure, including the flags.
  A positive result preserves validity. The index starts at 1 and can
  advance through 101 because the token sequence has length 1 through 100.
* At exhaustion, the positive cursor and the `Skip_At` contract equate
  skipping beyond the last byte with `Trivia_End = Text'Last + 1`.
  This also covers the empty remaining suffix and trailing nontrivia.

The nine direct dependencies and seven selector callers retain their
contracts. I checked their coverage and dependency rows in the retained
report from `20261215T060408-b8630b154d0e`. That full run **failed** at
9699:27. Its caller proofs relied on the helper contract. The repair
supplies focused evidence for precisely that missing equality.

## Focused native evidence

Run `20261215T140027-8e63a6c3d15d` preceded the repair commit. I verified
the captured Ada SHA-256
`f4c7d238dfd2f910374edbf3764f05c916fb746792ef633708a21f22f09a352e`
against the reviewed commit. I checked 2,732 input hashes, 12 tool hashes
and 87 retained report hashes. The journal selected the whole helper at
9697 under final policy with 8 workers on CPUs 0–7, 60 seconds and
4,000 MiB per prover. Managed time was 312.356 seconds, including
300.005 seconds in the native tool.

The SPARK report shows full coverage of `Silver_Output_Profile.Read_Form`.
Its two flow and fifteen proof rows agree with the SARIF passes and
summary. They include termination, data dependencies, runtime and call
checks, initialization and preservation of both invariants, the variant
and the unchanged postcondition. The earlier sixteenth proof row was the
second `Scan_Suffix` precondition at 9714. The new right operand
`Form_Result` has no precondition. No required obligation was suppressed or justified.
Z3 returned Valid in all 115 groups, including the postcondition in
24.2257 seconds. Some other attempts were signaled. The other SARIF rows
are the reviewed 298 vendor validity diagnostics and 426 recursive
contract or numeric variant limitation notes.

## Source binding and Lean evidence

I followed the handwritten `OutputProfileBodySource` binding through the
workspace source link to the authoritative Ada file and checked its binary
Lake dependency. At both revisions I reconstructed the source from all
11,804 certificate leaves, including the final newline, checked the
11,803 joins and their operands and compared the concatenated tokens to
the generated token list and all 13 reviewed parts. The repaired 733,708
bytes yield 125,870 tokens. Only the invariant fragment changed. The
generated changes are confined to `OutputBodyLines0`, `OutputBodyLines5`,
`OutputBodyLines6` and `OutputBodyCertificate`. The handwritten Lean change is in
`ReviewedOutputShape.outputImplementationPart10`.

`actual_complete_shape` in `OutputSourceBridge` binds the shape to
certified tokens. The single-form, procedure metadata and direct-use source checks
retain the exact refinement. `FormEquations.readForm` still covers invalid
and exhausted-budget inputs. The executable equality imported by
`ProcedureDirectUsesMeaning` still requires native discharge.
`finite_dispatch` in `StaticTaskToolDriver` preserves the finite route.
`physical_delivered` in `StaticTaskDelivery` requires a finite decline and
carries the #543 F3 exclusion from `StaticTaskInspectSource`. Workers have
no wrapper, getter or output values to copy back. No task grammar, execution or producer
assumption changed.

| Linux x86-64 run | Scope | Modules | Declarations | Runner seconds |
| --- | --- | ---: | ---: | ---: |
| `20261215T140646-b7cccf3d6eaa` | Focused | 2,704 | 265,912 | 11,581.562 |
| `20261215T172007-2eb8757f6bb7` | Complete with provenance | 3,017 | 290,597 | 130.111 |

The focus selected `Silver.StaticTaskDelivery`, `Silver.OutputSourceBridge`
and `Silver.ProcedureDirectUsesMeaning`. The log shows the binding, three
changed line modules, certificate, shape and relevant source checks rebuilt.
Both logs cover all 48 static task modules. I compared the journal inputs,
tool hashes, receipts, logged modules, exit statuses and fresh audits.
Both runs used Lean 4.34.1, three Lake workers, three threads per process,
CPUs 5–7 and 16,384 MiB per process. These were incremental checks with
no independent kernel replay. The only recorded foundations were
`propext`, `Classical.choice` and `Quot.sound`.

The shared 3,133-input digest is
`acd7953e4e40d62814c9f051fcf87f641172056a5cfe12e0436d54a01c279eed`.
It excludes generated candidates. I separately matched all 3,019 complete
workspace files, including 46 candidates, to the committed bytes and
recomputed all 18,094 compiled artifact hashes. The complete audit covers
the entire source module inventory. The focused receipt gives no separate
compiled artifact inventory.

## Review accounting

I used static inspection and hashing only, with CPU-intensive work bound
to CPUs 4–7. I ran no build, test or proof. The selected reviewer was
GPT-6.3 Astra at Max. Exact runtime model and effort, token counts and
cost were unavailable.
The review ran on 2026-12-15 from 17:23:01 to 17:27:29 UTC
(268 seconds elapsed).
