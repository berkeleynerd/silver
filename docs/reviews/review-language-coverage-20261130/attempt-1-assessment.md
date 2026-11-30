# First attempt is incomplete

Assessment on 2026-11-30 after inspecting the actual child outcomes and lead output.

- Managed run: `20261130T115525-6ec77a09cfcc`; session `d6d8abf8-4e36-45d5-9c08-377d353d61b7`.
- Native Workflow recovery ID: `wf_ed490e64-54b`.
- Callables and values returned complete specialist reports. Exact journal results are copied to `completed-specialists/`, with their source and hashes in `sources.json`.
- Coverage and completeness were stopped before they returned reports. The final workflow notification is `stopped`, with those two scopes in `error` state.
- At 12:24:58 UTC the CLI ended after its ten-minute background-wait ceiling. `native/stderr.log` records the timeout and the supported `CLAUDE_CODE_PRINT_BG_WAIT_CEILING_MS=0` override.
- `report.md` explicitly says it is a status note, not the review. No consolidated review or validated final inventory exists in this attempt.
- CLI exit 0, managed success and `native/exit.json`'s `successful_result: true` establish neither four-scope coverage nor final consolidation. The launcher's first-attempt predicate was insufficient. Original records are preserved unchanged; this assessment qualifies them.

Recovery must retain the first two reports, use native Workflow replay with the same script/call order, complete the two interrupted scopes and then obtain the lead consolidation. Use the requested Fable 5.2 / Max / Ultracode settings, the existing managed allocation, and the invocation-local background-wait override. Keep stdin available through interim lead results and require actual complete scope outcomes before accepting a final review. No proof run, source change or ordinary-Fable fallback is authorized by this recovery.

Issue #442 tracks the owner-authorized planning response. The initial count of 54 remains provisional.
