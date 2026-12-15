# Protected receipt execution review and Linux Lean check

## Independent proof review

On December 14, 2026 a fresh reviewer examined
[`8ad2d8bbf8`](https://github.com/berkeleynerd/silver/tree/8ad2d8bbf802be8ac3068aa454db48770ba59a32)
against [the original review target](https://github.com/berkeleynerd/silver/tree/e6743ccba0a7c5e98685634b680c52b25e8f0516)
for [#532](https://github.com/berkeleynerd/silver/issues/532).
The assignment used GPT-6.3 Astra at Max effort. Separate confirmation
of the live model and effort, exact elapsed time, token counts and cost
were unavailable. The read-only review took roughly four minutes within
15:55–16:00 UTC. The reviewer examined the implementation, proof and
claims, with particular attention to M1 and L1–L6. The reviewer ran no
builds, proofs or tests.

**No blocking proof finding.** The reviewer traced the connection from
`packed_safety` through `Observed` and `Decoded` to both evaluated readers.
The same issued packet supplies the directory from which the application
assessment obtains its evidence. The guard uses the derived ceiling in
the Main report context. The gate conclusion is indexed by the original
source. The review identified no loss of the admitted producer byte domain.

The review retained the limits on producer fidelity, stable workspace
observations, the external tool contract and manual review of the meaning
of native primitives. Raw report success and actual publication remain
separate. This review addresses proof correspondence. The renewed
complete native audit, regression coverage and final delivery decision
have their own evidence.

**Clarification adopted.** On a failing ALI parse, `Ali.Native.reader`
can discard partial writes to the current unit's arrays. Ada may retain
those writes in the final receipt. The failure result concerns the false
success flag and unresolved assessment. The [assurance statement](../../../assurance.md#library-level-protected-scalar-object)
now distinguishes this result from equality of the checked receipt on
supported files. It also locates the two styles of admission binding.

## Validation by the integration lead

The final [complete Lean receipt](lean-complete-532.json) covers the
same revision. The preceding focused run `20261214T155521-841f6cf52256`
built `Silver.ProtectedObserved` and `Silver.ProtectedCurrentSourceSafety`
and freshly audited 261,115 declarations. The complete run
`20261214T155923-aa0d46434c9f` used Linux x86-64, Lean 4.34.1, a 64 MiB
stack and CPU 6. Six workers were reserved for the compiler audit and
one for regression. The complete command was

```sh
ulimit -S -s 65536
taskset -c 6 python3 -u scripts/check_lean.py --task '#532' \
  --workers 1 --threads 1 --memory-mb 16384 \
  --resource-reason "host's eight-CPU allocation shared with six native workers and one regression worker" \
  --provenance
```

The incremental build reused a local object cache. The fresh audit
enumerated all 2,964 project modules and checked 283,047 declarations.
Only `propext`, `Classical.choice` and `Quot.sound` were allowed.
This run did not perform a clean build or a separate kernel replay.

The lead verified the archived journal, phase results, tool hashes,
3,076 inputs, 2,966 workspace files and 17,776 artifact hashes against
the committed snapshot and the build workspace. The module inventory
equals the prior complete inventory plus 32 new modules. Every changed
input matches the Git delta from `006bd7af11`. The input and artifact
comparisons are independent of the count of Lake jobs.

## Regression inputs affected by the final Lean changes

The separate full regression checkout at `397e1cf5ee` has the same
compiler, scripts, samples, catalogue and test files. Its Lean source tree
predates the final reader and gate changes. Two test modules scan that
tree, including the platform fixture that copies the project sources.
The lead therefore ran both entire modules again at `8418b68bba`.

[Linux run `20261214T160624-bb11645d521c`](lean-tree-tests-532.json)
passed all 33 methods selected by `-k test_lean_source. -k test_platforms.`.
The runner used CPU 6 and a 64 MiB stack. The tests ran without mount
privileges in private storage at `/tmp`, with fixture Git discovery checked
before launch. The lead verified all 3,323 recorded input hashes and the
unchanged compiler and image adapter hashes before and after the run.
These are replacement results for the same 33 methods in the full
inventory. They do not increase the number of distinct methods.
