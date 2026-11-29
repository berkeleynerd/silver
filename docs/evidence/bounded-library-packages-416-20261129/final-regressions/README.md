# Current build and complete regression attempt — 2026-11-29

**Complete regression/sample coverage was independently accepted on November 29
at `cd71121f75`.** The original complete attempt below remains failed. Accepted
coverage combines its 800 unaffected passes with 17 fresh affected-file passes;
no required literal test ID is uncovered, failing or skipped. Final Rosetta
inputs and concrete delivery-candidate review remain separate.

Current compiler build `20261129T131445-1d2be3609aff` passed with actual outer exit
zero in 11.029 seconds. Full suite `20261129T131503-f46328209465` then ran all
817 literal test IDs in 8573.076 seconds and ended with actual outer exit one:
816 passed, one error, zero failures/skips. The 817 executed IDs exactly match
discovery; removing only the duplicated `tests.` import prefix accounts for nine
shared-binding methods and gives 808 normalized identities across 59 test files.

The sole error is
`test_lean_source.NativeCertificateTests.test_generated_certificates_and_witnesses_remain_kernel_checked`.
Its traceback reaches `tests/test_lean_source.py:483`, then
`proof/generate_source_certificate.py:213`: `ZeroDivisionError` while computing a
recursion budget using `_RFL_TOKEN_LIMIT`. The fixture patches that limit to zero
to force its explicit-witness path. This is the observed exception, not a timeout.
The [retained test-only repair](../certificate-fixture-repair/README.md) changes
the two forced limits from zero to one, preserving the explicit witness paths
for the actual two-/four-token fixtures and every positive/negative assertion,
helper build, memory/thread option and watchdog. Complete affected-file run
`20261129T154245-222e07bdd870` passed all 17 tests in 69.856 seconds with real
outer exit zero. No production/proof source repair or whole-suite/sample rerun
was required.

Both expensive sample methods passed in this attempt. The manifest method
covered 95 original programs and 158 primary/argument cases, including Include a
file, Queue/Definition and the private counter. It checks admission, application
proof/report audit, exact original-unit snapshots, build and byte-exact execution
results. The maximum dynamic-expression method also passed under its unchanged
three-hour watchdog. The complete suite additionally includes its real native
Lean/module-invalidation probes and negative GNATprove static-contract test.
These examples exercise language rules; the separate complete native/Lean source
assurance supplies the language-wide argument.

Actual platform: Linux x86_64. Both commands used automatic eight-worker grants,
CPU affinity 0–7 and an observed 16,777,216-byte stack. Relevant primary inputs
matched all 154 tracked native inputs, 1,779 complete Lean source inputs and
fourteen native/Lean tool hashes before execution and at terminal. All frozen
regression inputs remained unchanged. The compiler binary SHA-256 before and
after the suite was
`dcfe69c0218225de9f5c69040722aafd0a81d4a84164faf56827be5c2e48d122`.

[terminal-summary.json](terminal-summary.json) records the actual phases, IDs,
counts, source/tool applicability and binary stability. The
[test inventory](test-inventory.json) and [executed IDs](executed-test-ids.json)
retain literal and normalized accounting. The compressed
[run packet](run-packet.tar.gz) retains managed event/native logs, actual outer
records, exact input maps and collection scripts; [its digest](packet-sha256.json)
and [independent recheck](independent-packet-recheck.json) verify all 37 archive
members and the four original managed event/log files. Native complete proof and
Lean/source/module/axiom/provenance evidence are separate retained checkpoints;
no successful complete proof was repeated for this documentation.

The durable tmux session and managed lease ended; terminal capture observed no
active managed run and all eight workers released. Selected delivery settings
were GPT-6.1 Sol / High; runtime model/effort and token/cost telemetry were not
independently confirmed. The live harness goal was null; CLI memory was not
updated. The [verbatim independent acceptance](coverage-acceptance.original.md.gz)
and [complete interim/preflight/reuse snapshot](coverage-review.original.md.gz)
are preserved with [raw/compressed hashes](coverage-review-snapshot.json). That
review independently compared every actual per-ID outcome, all 1,994 input
files and the exact two-literal test delta, and accepted 800 retained plus 17
fresh passes. Its actual matching turn context confirmed GPT-6.2 Astra / Extra
High; its recorded telemetry is preserved in the original report. This is the
repair/inventory acceptance, distinct from final docs/Rosetta candidate review.
[Final Rosetta tests and concrete-candidate closing acceptance](../final-rosetta/README.md)
subsequently passed. The final reviewer independently accepted the 788 retained +
17 certificate-file + 12 Rosetta-file composition; the original failed attempt
and the earlier 800-plus-17 acceptance keep their recorded scope.
