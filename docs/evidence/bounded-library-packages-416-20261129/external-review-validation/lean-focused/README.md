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

## Handoff after the initial model checks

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

At that handoff the downstream wrapper calls, arbitrary-reading agreement,
complete import model, authoritative output-body source and complete provenance
checkpoint still required validation. The native and Lean jobs shared the
eight CPUs. The runtime model/effort and team token/cost measurements were
unavailable.

## Wrapper calls and original-reading checks on 2026-11-30

The three focused Linux x86_64 runs below each exited zero and ran a fresh
axiom audit under Lean 4.34.1. Each used the automatic eight workers and eight
threads, a 16,384 MiB per-process limit and a 16 MiB stack. Each audit found
only `propext`, `Classical.choice` and `Quot.sound`. The archive records the
input commit plus the exact working-tree patch captured before each run.

| Managed run | Checked commit | Focused targets in `Silver` | Audited modules | Audited declarations |
| --- | --- | --- | ---: | ---: |
| `20261130T010245-ec148612ed5e` | `a2e193f5e4` | `ApplicationPackageNativeWrapperSignature`, `ApplicationPackageOriginalSelection` | 995 | 92,352 |
| `20261130T010847-71a473be7ee8` | `c407760164` | `ApplicationPackageNativeWrapperCalls` | 809 | 86,455 |
| `20261130T011059-38ac26b6aba2` | `cc0f247c5c` | `ApplicationPackageNativeWrapper`, `ApplicationPackageOriginalToolAssurance`, `ApplicationPackageNamesSourceCandidate` | 1,085 | 96,950 |

The signature proof carries the exact component types at the updated header
position, the duplicate-name decision, the formal-start update and the frame
at the next iteration. It uses the existing signature execution and the
unchanged final result on the zero-formal path. The original-reading proof
projects the first argument position and rewrites the literal using the
same parsed parts.

The callee proof transfers a complete specification execution to the actual
Signature procedure for every reached loop frame. A returned failure retains
its original result. A ready exit uses the same finishing fields. The checked
wrapper consumes these native operations, its bounded charge loop and its
metadata, function and procedure guards. The aggregate also audited the
original-tool endpoint and the copied name-token candidate. The authoritative
source comparison, joint import model and complete provenance audit are
separate checks.

| Earlier managed attempts | Recorded result |
| --- | --- |
| `20261130T005239-3ea81a1eca04` | The name candidate, original syntax, Main string bounds and original assurance built. Native Signature and original argument selection failed. |
| `20261130T005535-4ce3eab2837c`, `20261130T010021-702bcbc7bc96`, `20261130T010200-ca2f8578b591` | Original selection built. The signature retry first exposed the syntax of the state-validity dictionary, then the ready result under the two dictionaries and the unreduced ready match. |
| `20261130T010353-c27db4cf3ec1` | The original-tool endpoint built. The callee module reported helper visibility, result-proof syntax, a deprecated lemma and elaboration failures. |
| `20261130T010542-0a5d4bb961ee`, `20261130T010745-a22a05f04804` | Concrete specification execution exceeded the heartbeat budget. Transporting the result first over a symbolic signature slot elaborated at the existing budget. Two unused public parameter diagnostics remained until the proof named their interpreted specification result. |
| `20261130T010952-0eee42f8998a` | Three wrapper guard rewrites encountered local text bindings. Reducing those bindings exposed the pooled slice and unit prefix used by the guard equations. |

The run archive contains all eleven attempts in
order. It includes the managed events and logs, the driver's commands, source
diffs and outer exits, the recorded diagnoses and the three successful audit
files. For each success, all 1,796 source/configuration inputs were rehashed
against that Git tree and both installed builder binaries matched. Each
captured patch matched the Git delta to the checked commit, and every archive
member was read back and compared to its original bytes. The archive SHA-256
is `2a47df08367f52c3f64936a516dd3a918870a82fc61b678870e607b073598205`.
The lead recorded Astra / Max for this validation work. Managed time and
maximum child RSS are in the archive index. Runtime model and effort, token
counts and cost were unavailable. [Run archive](wrapper-join-runs.tar.gz)
