# Focused Lean checks for the package review repairs

On Linux x86_64, three focused runs of Lean 4.34.1 completed on the warm
`tmp/actual-name-step-416` worktree. The managed runner selected eight Lake
workers and eight Lean threads per process on CPUs 0–7, with a per-process
16,384 MiB threshold. Each successful run produced a fresh module/axiom audit
with exactly `propext`, `Classical.choice` and `Quot.sound` as foundations.

| Managed run | Checked source | Targets in `Silver` | Audited modules | Audited declarations |
| --- | --- | --- | ---: | ---: |
| `20261129T201023-f9759924bc50` | `dbc1cfc3fc` | `ApplicationPackageMainHeaderSyntaxUnique`, `ApplicationPackageNamesMeaning`, `ApplicationPackageProcedureReading` | 411 | 36,897 |
| `20261129T201133-7397bf86453b` | `dbc1cfc3fc` | `ApplicationPackageUnitHistoryUnique`, `ApplicationPackageModelImportsLibrariesBoolean` | 562 | 74,441 |
| `20261129T202450-20b3627b1c8b` | `2148350483` | `ApplicationPackageRecursiveModelSource`, `ApplicationPackageSpecificationSyntaxUnique`, `ApplicationPackageRoutineEffects` | 908 | 90,380 |

The last run elaborated the specification determinacy proof and reused
matching objects, including the recursive model and routine effects built
during earlier attempts. Its four proof-file changes make record construction
and guard reductions explicit, prove the grammar cursor bound from the empty
suffix, recover initializer equality from the parsed expression and project the
signature's unchanged metadata to the export table. The driver captured the exact
patch from `dbc1cfc3fc` before the run. Its bytes match the committed diff to
`2148350483c6bd9f823d5cdf5f3313210c436955`. All 1,796 recorded source and
configuration inputs and both builder binaries were rehashed for the three
successful runs against their corresponding inputs.

## Failed attempts

All five runs exited 1. Objects built during these runs were available to Lake
in later attempts.

| Managed run | Result and subsequent action |
| --- | --- |
| `20261129T201336-d9c8020bcb06` | Call syntax elaborated. Recursive control failed on record syntax and guard reductions. Expanding the full native wrapper in `analyzeBody_control` exhausted 2,000,000 heartbeats. |
| `20261129T201738-f5d37d44c968` | Recursive syntax elaborated. The remaining control errors concerned a nonzero guard and deprecated rewrite names under warnings-as-errors. |
| `20261129T201832-913215be5a5d` | Recursive control elaborated. Higher reader records, routine syntax and the original wrapper blocked the aggregate targets. The subsequent checks selected the independent model targets. |
| `20261129T202056-069f3118aa8d` | The recursive source model and routine effects elaborated. Routine syntax still needed an arithmetic contradiction for the exhausted cursor case. |
| `20261129T202137-e11226725f33` | Routine syntax elaborated. Specification syntax still needed reduced subtype projections and the export-table consequence of the retained signature fields. The final focused run above accepted both repairs. |

The [run archive](model-runs.tar.gz) contains each managed event stream, log,
driver command, exit, source diff and outer log, plus the three successful
focus-evidence files. Its index records the scopes, fingerprints, timings and
maximum child RSS. The archive contents were compared with the original files.
Its SHA-256 is `39e8c138f39a7eb07ce529e884c1a2ca9ac2f45b7fc19dabc04f2e5b5911ab5b`.

## Pending wrapper check

After the final pure-model check, the managed ledger showed zero reserved
workers. The lead received the eight CPUs for the complete native audit.
In the same warm worktree, `bb22e0575a` applies the phase-split wrapper from
`210e002b39` on top of the checked model changes. The wrapper theorem retains
its original statement over arbitrary callees and locals. The next isolated
target is `Silver.ApplicationAdmissionPackageComposition`, using the managed
runner after the native allocation is released.

```sh
python3 scripts/check_lean.py --task 424-review-lean --memory-mb 16384 \
  --target Silver.ApplicationAdmissionPackageComposition
```

Its downstream wrapper calls, arbitrary-reading agreement, complete import
model, authoritative output-body source and complete provenance checkpoint
still require validation. The complete native and Lean jobs share the eight
CPUs. The runtime model/effort and team token/cost measurements were unavailable.
