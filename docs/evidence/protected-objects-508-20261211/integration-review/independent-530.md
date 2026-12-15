# Independent review of the protected reader repair for #530

**Accepted for independent helper coverage and the corresponding Lean changes.**
I reviewed `67d3e2f2d5` on the governed inputs at `006bd7af11` and checked
their identity in candidate `bcfaec64f1`. I found no outstanding defect in
the [four procedures previously analyzed only at calls](native-coverage-530.md).

## Native coverage

The [reader](../../../../src/silver_protected_report_evidence.adb) gained
four checked `Global => null` aspects. Under SPARK 16.1 these prevent
contextual analysis and have no runtime effect. The procedures retain
unrestricted preconditions and operate only on their formals. None loops,
recurses or calls another subprogram. Termination follows by inspection.
None requests an `Always_Terminates` proof.

| Procedure | Coverage over initialized inputs |
| --- | --- |
| `Reset` | Any data, length 0–4,112 and either `Long` value. It clears the length and flag while retaining storage. |
| `Append` | The same domain and every character. At capacity it sets `Long`. Below capacity it writes at the new length in 1–4,112 and preserves the flag. |
| `End_Line` | Every parser, including failed states and mismatched counts. Zero fields return unchanged. Otherwise the row test cannot restore success, and section updates and cleanup still occur on failure. |
| `Scope_Event.Advance` | Every value 0–10. The guard fixes 10 and permits all smaller values to increment. It reads no enclosing scan state. |

I matched the [Linux whole-unit receipt](reader-530.json) to managed run
`20261213T222329-b92a7a1e28a1`, its build inputs and retained reports.
All 28 entities had full coverage. All 60 flow and 179 proof checks passed.
All 250 rows matched SARIF, including 11 diagnostics. No contextual notice,
skip, assumption pragma or suppressed obligation remained.

Against `20261213T010019-4806ad2c0a3d`, ten inlined checks became three
independent checks owned by `Append` (51–52) and `Advance` (522). All four
procedures gained their own dependency checks. `Reset` and `End_Line` need
no dynamic check. All other 232 obligations matched, including those in
`Read_Unit`, `Scope_Event`, `Event`, `Model_Byte`, `Read_Model` and `Assess`.
All 38 prior claims and 203 premise occurrences matched. The four new
absence-of-runtime-error claims and corresponding effects claims have
empty premise lists. The earlier driver selection checks the unchanged
`Silver.Compile` call and public `Assess` contract at the earlier policy.

## Source correspondence and limits

Only the same four headers changed in the Lean renderers. I checked the
ALI word, width and row rules, Why token handling and saturating field
updates against the unchanged executable statements. The Lake dependency
and `AssessmentBodySource` bind the actual Ada file. `Assess.body_exact`
checks the whole rendering and `Emitted.decode` uses it alongside the
file-derived receipt proof. The same proof invocation supplies the packet
in `Execution.observed`. The edits introduce no new author facts, change
to obligation generation or premise for automatic discharge.

I matched both [focused](lean-observed-530.json) and [complete](lean-complete-531.json)
receipts to the journals, manifests and logs, all 3,044 inputs to the
candidate, and selected reader artifacts to the workspace. The unchanged
retry at 16,384 MiB rebuilt the equality after the 8,192 MiB failure.
The incremental complete audit covered 2,932 modules and 280,676 declarations
with only `propext`, `Classical.choice` and `Quot.sound`. No separate kernel
replay ran. The successful projection retains the documented producer,
stable I/O and external tool assumptions. It does not establish arbitrary
damaged-file behavior. Full native run `20261213T223647-e51b206cfa2b`
was still active. Its terminal audit and delivery acceptance remain pending.

Read-only Linux x86-64 inspection on 2026-12-14 spanned at least 179 seconds
from 02:02:50 to 02:05:49 UTC. GPT-6.3 Astra Max was selected. Only the
GPT-6 family was runtime-confirmed. Exact variant, effort, tokens, CPU time
and cost were unavailable. I launched no builds, proofs or tests.
