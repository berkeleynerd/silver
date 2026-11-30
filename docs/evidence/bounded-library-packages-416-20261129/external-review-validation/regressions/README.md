# Fresh final regression batches

The owner's one-attempt launcher completed on Linux x86_64 at frozen primary
`7b1bcce6dffc94066e62be20789558e7c9302e30` with **31 explicit `ok` outcomes in five
managed batches**. Actual launcher exit was **0** at
`2026-11-30T05:26:07.159530+00:00`; its source-input comparison succeeded.
No test was launched or retried during this evidence collection.

| Batch | Managed run | Fresh `ok` IDs | Outer seconds | Managed seconds |
| --- | --- | ---: | ---: | ---: |
| `source-policy` | `20261130T052117-5b378818bef6` | 8 | 14.968 | 11.771 |
| `platforms` | `20261130T052132-411911517d81` | 16 | 231.968 | 228.743 |
| `package-names` | `20261130T052525-00357cfb28c7` | 5 | 21.384 | 18.142 |
| `catalogue` | `20261130T052547-4fd9f56206c4` | 1 | 7.478 | 4.232 |
| `native-auditor` | `20261130T052555-1da21ca2c4f7` | 1 | 11.599 | 8.366 |

Every batch has an actual outer exit zero, managed test-phase return code zero,
and managed terminal `success`. The managed finish's `returncode` field is null;
the explicit test-phase return code and launcher batch exit are the exit evidence.
All **31 distinct literal test IDs** and their terminal outcomes were parsed from
both the per-batch outer log and immutable managed `native.log`; the two sets
agree, including tests whose `ok` is printed on a later line. Exact IDs,
commands, durations and allocations are in [summary.json](summary.json) and the
archive's derived result list. The batches cover eight source-policy methods,
16 platform methods, five package-name methods, catalogue equality and the
original-source-metadata native auditor.

## Actual discovery and review boundary

The launcher's recorded discovery contains **822 executions and 822 distinct
literal IDs**, no duplicate IDs and no discovery errors. Removing only a leading
`tests.` gives 813 distinct normalized IDs. All 31 fresh IDs occur in the actual
literal inventory. Sorting the literal IDs and encoding each as UTF-8 plus one
LF gives SHA-256
`e06a5f1b5874341af363830bad7d5e63237e2f5c63e1a63918bf85544353abb4`,
matching the independently reviewed expected inventory. This collection reads
the recorded discovery; it does not run discovery again.

The independent preflight, retained in the archive at
`review/regression-reuse-preflight.md`, proposed 789 prior passes plus two recent Python passes plus these 31 fresh
results. Final per-ID union and applicability acceptance remain with the lead
and independent reviewer. This packet makes **no complete 822-test coverage or
pass claim**. The original full run `20261129T131503-f46328209465` remains a
failed run: outer exit one, 816 passes and one error. Its historical result is
unchanged. Native and Lean/source assurance have separate scopes.

## Frozen inputs and settings

The launcher's before/after maps contain **2,011 tracked source/configuration
inputs** and are byte-for-byte equal. Each captured SHA-256 also matches the Git
blob at the frozen primary commit. The scope covers tracked `src`, `scripts`,
`tests`, `proof`, `samples` and `catalogue` files plus selected project/Alire and
Rosetta files, as the retained launcher defines. Documentation outside that
selection is not silently included in this input scope.

All five managed prepared input maps are equal and contain **2,019 entries**:
the same 2,011 tracked inputs plus the compiler, three generated Ada context
files, three Alire/toolchain context files and the Python executable. All eight
extra hashes matched their files during collection. The compiler digest agrees
before/after and in all five managed maps:
`85fcb5fadc8b5f04fe773767dff1249ca4649ae002befd89d56bb6f3eb1dda1e`.
The Python executable, resolved to `/usr/bin/python3.14`, has SHA-256
`81d98c05d0d5ac32bc02a56e9354e7826556f94fbb2df9d399083ef38dbd1068`.
Exact context digests are retained in the summary and full managed events. This
packet does not claim that the fresh maps captured a broader set of GNAT/Lean
executables. Compiler, tool binaries, generated context and caches are not copied.

The launcher recorded a **16,777,216-byte (16 MiB) Linux soft stack** and an
unlimited hard stack (`-1`, `RLIM_INFINITY`), with **CPUs 0–7**. Its children
inherit that soft stack. Each managed batch recorded the same CPU affinity and
**eight automatic workers**. The launcher ran from `2026-11-30T05:21:10.846200+00:00`
to `2026-11-30T05:26:07.159530+00:00` (296.313330 seconds).
Batch outer, managed and unittest durations are different measured intervals;
the exact records are preserved. Stack/worker settings describe these actual
batches, including the seven refreshed native methods.

## Evidence and collection

[run-packet.tar.gz](run-packet.tar.gz) retains **34 archive members**:
the exact one-attempt launcher and launch/terminal/driver records, pre-launch
managed status, before/after input maps and compiler records, actual discovery,
five batch outer logs and exit records, all five immutable managed event streams
and native logs, the preflight, and derived input/result/inventory records.
Every member was read back and compared byte for byte against its original
file or derived Git/input record. [artifact-manifest.json](artifact-manifest.json)
records original locations, sizes and SHA-256s.

Collection used only completed evidence/Git reads and writes to this four-file
packet. No tests, discovery, native/Lean/prover or managed validation process was
launched. Primary sources, tools, proof files and caches were not changed.
Selected routine setting was GPT-6.1 Sol / High; actual live model/effort and
whole-team token/cost measurements were unavailable. CLI memory was not updated.
Refs #416, #437 and #441; this packet does not close these issues.
