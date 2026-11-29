# Certificate fixture repair and affected-file validation

The complete Linux x86-64 regression run
`20261129T131503-f46328209465` finished with one error after all 817 tests ran.
Its original failed result is retained in
[final-regressions](../final-regressions/README.md), packet SHA-256
`227c2165288302e4ca340b80630aed1d054c4ff842e0eb959d9529069cf353ab`.
This repair does not reclassify that run as successful.

The terminal traceback identifies `ZeroDivisionError` in
`generate_source_certificate.py:213`. The certificate test mocked
`_RFL_TOKEN_LIMIT` to zero to force the explicit flattened-token witness.
The generator's existing size-based recursion budget also divides by that
limit. The error therefore arose before the first explicit-values certificate
was generated; it was not a subprocess timeout or rejected kernel proof.

Only the two test-only mocks in `tests/test_lean_source.py` change, from zero to
one, with one explanatory comment. The ordinary fixture has two tokens and the
compact fixture four, so both still exceed the limit and select
`kernel_exact (Eq.refl fixtureTokens)`. The pure-generator reproducer records
the same exception at zero and the selected witness and bounded recursion
options at one. Restoring only those two literals reproduces the original
entire-file Python AST. All certificate, byte, token, false-witness, failure
artifact and axiom-audit assertions remain unchanged, along with fresh helper
compilation, `-j1`, `-M2048`, warnings-as-errors and the 60-second watchdog.
No compiler, proof, generator, script, sample, catalogue or configuration bytes
change.

The complete affected file passed through the managed runner:

```sh
taskset -c 0-7 python3 scripts/dev.py test \
  --task packages-416-certificate-fixture-repair -- -p test_lean_source.py
```

Run `20261129T154245-222e07bdd870` passed all 17 methods in 69.856 seconds,
including the entire native certificate method and its later compact-witness
and invalid-byte controls. Its test phase and actual outer process exited zero;
the managed finish records `outcome: success` with its normal null return-code
field. The durable tmux launcher set a 16 MiB stack and CPU affinity 0–7, and the
managed allocation was eight automatic workers. The native certificate probe
keeps its existing one-thread per-process setting. All workers were released
before retention. The frozen delivery input maps are identical before and after
this rerun, with only the repaired test file differing from the original full
run. The compiler binary remains
`dcfe69c0218225de9f5c69040722aafd0a81d4a84164faf56827be5c2e48d122`.

Discovery still yields precisely the original 817 literal IDs, or 808 after
normalizing the known nine `tests.` module aliases. The proposed composition is
17 fresh affected-file passes and 800 retained full-suite passes; the
per-ID coverage record accounts for every original literal ID. The retained
results include all 95 sample programs / 158 execution cases and the maximum
dynamic-expression check. There was no second full suite or sample run.

The only changed Python behavior is inside the native test method.
`test_lean_evidence.py` imports unchanged module-level `EMBEDDED` and `GENERATOR`;
the two mocks remain context-managed and restore the generator limit. The
affected-file rerun covers all methods in the edited file. Its helper objects
and generated/audit fixtures stay in the method's temporary directory. No
shared production artifact is changed. Separate retained source/tool
comparisons still match all 154 native tracked inputs, 1,779 Lean source inputs
and fourteen native/Lean tools, preserving the successful complete native
`20261129T043024-b45e098e3922` and Lean/source-correspondence
`20261129T042410-aab88f744c07` checkpoints.

The independent delivery reconciliation reviewer owns acceptance of the repair
and complete-inventory evidence reuse under `development.md`; this
implementation packet does not substitute for that review. Final support and
Rosetta promotion remain with their existing owner after acceptance.

`terminal-summary.json` records the actual run and evidence scope;
`fixture-reproducer.json` and `ast-invariance.json` record the narrow repair.
`composed-test-coverage.json.gz` lists every test's proposed covering run.
`retained-files.json` hashes every retained file and its uncompressed bytes.
The complete affected-file log, managed events/native log, input maps,
proof-applicability comparisons and inventories are retained as gzip files;
the executable launcher and retention collector are also included.
The collector separately verified all 37 members of the original failed packet.

Policy selection for this established harness diagnosis is GPT-6.1 Sol / Extra
High. This agent inherited its live settings; independent runtime model/effort,
token and cost telemetry are unavailable. Measured test and launcher durations
are in the run records. No harness goal or CLI-memory update was made. Work is
limited to #416 / PR #424 merge readiness; no merge, successor work or Worca
change is included.
