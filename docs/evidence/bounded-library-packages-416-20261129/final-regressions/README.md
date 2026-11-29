# Current build and complete regression attempt — 2026-11-29

**Final coverage acceptance remains pending.** The complete attempt below remains
failed; successful repair checks and independent full-inventory applicability
review must be recorded separately before feature readiness.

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
The designated repair thread owns the minimal evidenced test-only correction and
complete failed/affected-file checks. No production/proof source repair or whole
suite/sample rerun is claimed here.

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
updated. Independent repair/reuse acceptance, final Rosetta checks and concrete
final-candidate closing acceptance remain pending.
