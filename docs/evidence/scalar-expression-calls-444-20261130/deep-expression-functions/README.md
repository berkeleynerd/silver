# Deep expression-function producer packet — 2026-11-30

This retains the original seven-run #464 discovery packet for #444, unchanged,
from `tmp/expression-functions-464-producer/multiplication-chain-20261130/`
in the primary feature checkout. Retention started from
`5fddc06a9fef9fb530137eecdc844b4f961783a6`; this commit identifies the retention
context, not a compiler/proof checkpoint established by these experiments.

The [original review](producer-review.md), [fixture inventory](fixture-inventory.json),
[report inventory](report-inventory.json), [artifact manifest](artifact-manifest.json)
and [raw archive](producer-artifacts.tar.gz) preserve the source, results and
proof-design limits. The [retention verification](retention-verification.json)
records the original file digests and checks performed here. All 61 archive
members match their manifest hashes, sizes and retained original bytes. The
seven managed command/input/tool records, native/SARIF identities, coverage and
termination inventories were cross-checked. Original auditor acceptance was
retained as recorded; the auditor was not rerun.

Applied source snapshots are the archive's `expr08`, `expr16`, `expr30`,
`block30`, `guard-expr`, `guard-block` and `formal-neutral` directories. Each has
the unchanged `input/main.adb` and `input/program.gpr`, original managed logs
and native/SARIF/summary reports. Exact source and GPR digests are in both
inventories. The maximum-depth and guarded expression/block pairs agree after
replacing only their function-body spelling. Both Guarded translations and
sessions, plus the captured expression SMT task, are archived. Original
process-sample and compressed SMT files are also copied here to preserve the
review's links; the manifest identifies the decompressed SMT archive member as
`guard-expr/diagnostics/upper-overflow.smt2`.

All original runs were Linux x86_64 experiments using the separate
`packages-416-proof-timeout` installation. Its 12 captured executable digests
match earlier producer run `20261130T154427-0ef009045fd1`. Each run used one
managed worker on guest CPU 0 within the eight-CPU host allocation, with
`-gnat2022 -gnata -gnato` and GNATprove FSF 16.1.0:

```text
-U --mode=all --report=all --warnings=continue --checks-as-errors=on
--level=2 --prover=cvc5,z3,altergo --steps=100000 --timeout=0
--memlimit=1000 --no-loop-unrolling --no-inlining -j1
```

The guarded pair has equal scopes, declared domains and 64 reported checks.
The expression run took 547.376 seconds; cvc5 exhausted 100,001 reported steps
on one primitive overflow goal after 501.561 seconds, then Z3 proved it in
0.033147 seconds. The block run took 15.830 seconds; cvc5 proved both primitive
overflow goals in about 0.01 seconds each. The expression translation has 27
additional defining axioms. This is observed search sensitivity within two
successful portfolios, with no whole-portfolio failure established.

The initial `Unused_Input` spelling masked the unused-formal advisory. The
neutral-`X` pair records the exact `UNUSED_VARIABLE` warning for each body form
and a mandatory termination witness for each function. Warnings discharge no
safety check.

These experiments establish no universal resource-bound or solver-completion
claim. The original review requires actual-source context, defining-equality
and split-goal correspondence under the existing `boundedProofCompletes`
premise; it adds no trust assumption. Full capability assurance remains pending
in the [capability record](../../../scalar-expression-calls.md), under the
existing [assurance boundary](../../../assurance.md). No compiler, prover or
fixture was run during retention. The producer review records selected GPT-6
Astra Max; this retention worker selected GPT-6.1 Sol Extra High, with runtime
model/effort and token/cost telemetry unavailable. Its file-verification time is
recorded separately and is not whole-team elapsed time.
