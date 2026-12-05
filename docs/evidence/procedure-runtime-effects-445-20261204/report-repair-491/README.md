# Application report repair checkpoint

On December 4, 2026, the combined Ada and Python controls passed all 140
selected methods on Linux x86-64. The #486 SARIF witness repair is
`3cc7d95d904ab5a27c96c4e48e0cfb50eeb771e6`. The #491 application Effects
predicate repair on top is `c4f23625a6d06f824678e1b1ca55f71087f1b663`.
The latter and isolated repair `9b61853e773edb31aac1ac3fb993f63292c7683c`
have the same Git tree, `c2ea15ffcfa44732178fec7870a6f5d3db5c20a9`.
[Witness finding](https://github.com/berkeleynerd/silver/issues/486) · [Effects finding](https://github.com/berkeleynerd/silver/issues/491)

| Check | Managed run | Terminal result |
| --- | --- | --- |
| Python witness controls before the Effects repair | `20261204T140920-cfec6ce92786` | 92/92 passed. [Log](20261204T140920-cfec6ce92786/native.log.gz) |
| Rebuild of the native compiler | `20261204T141155-d196e0015939` | Passed with the combined commit's Ada report body. The build captured the preceding Python auditor. [Log](20261204T141155-d196e0015939/native.log.gz) |
| Combined four test selections | `20261204T141307-841cdab3700d` | 81 evidence methods, 43 native library-report methods, 11 procedure evidence methods and five native procedure-report methods passed in 44.719 seconds of unittest time. [Log](20261204T141307-841cdab3700d/native.log.gz) |
| `Assumption_Scope:1118` | `20261204T141918-eeb30c6da499` | All-mode analysis, one flow record and zero proof diagnostics. [SPARK report](20261204T141918-eeb30c6da499/silver_library_reports.spark.gz) |
| `Permitted_Reference:1129` | `20261204T142216-679879a1cc51` | All-mode analysis, one flow and one proof diagnostic, both passed. [SPARK report](20261204T142216-679879a1cc51/silver_library_reports.spark.gz) |

The combined test run captured all four changed files at the bytes in the
combined commit. Its compiler executable had SHA-256
`989d9440c8bb187fbcc5a5989571a2bf5c79d4fc6fcb7d193f5f61d7f9a507a7`.
The Ada body SHA-256 in the rebuild, combined tests and both focused proofs
is `fea0ff27bb4902fc97aa9e34d2f96de15f45c01889016a710e04989bb5e738bd`.
The combined tests exercised the four genuine producer packets and changed
the runtime assumption predicate under an Effects claim in original Main,
local procedure and package procedure reports. Each proof used the standard
level-2, 60-second portfolio on the full selected helper. The SPARK skip and
`pragma_assume` arrays are empty. All five runs used four workers on guest
CPUs 0–3. The manifest gives the captured source hashes, scopes and file
digests for the original logs and managed events. [Run manifest](runs.json)

At the 14:23 UTC checkpoint the next full-contract selector was
`Reference_Policy` at `silver_library_reports.adb:1534`. In the warm
`tmp/named-array-parameters-410` worktree, check the #491 managed status and
the selector sequence's `tmp/procedure-effects-445/native-design/fea0ff27bb-report-selectors/results.json`
before launching a selector. On the recorded allocation the command is

```sh
ulimit -s 16384
export TMPDIR="$PWD/tmp/procedure-effects-445/native-design/tempfiles"
taskset -c 0-3 python3 scripts/dev.py prove --task '#491' --jobs 4 \
  --resource-reason "share host's eight-CPU allocation with concurrent focused Lean verification" \
  --subprogram silver_library_reports.adb:1534
```

At 14:23 UTC, native caller checks, independent repair review and the final
integrated checks were still in progress.

## Complete selected contracts at 14:50 UTC

All 18 selected report helpers passed on the same Ada body. GNATprove
analyzed each named subprogram in mode `all` and discharged all 31 flow
and 291 proof diagnostics. The raw reports have empty `skip_flow_proof`,
`skip_proof` and `pragma_assume` arrays. The coverage manifest records
the ordinary modular dependency rules separately, along with every selector,
run ID, solver outcome and retained artifact hash. [Full coverage manifest](focused-contracts.json)

| Complete contract | Managed run | Flow checks | Proof checks |
| --- | --- | ---: | ---: |
| `Mixed_Dependencies_From:5518` | `20261204T143148-d52f4e1343f2` | 1 | 42 |
| `Mixed_Dependencies:5574` | `20261204T143533-ee618fc51a45` | 1 | 33 |
| `Dependency_Checks_Agree:5940` | `20261204T143755-e615391abe80` | 1 | 11 |
| `Mixed_Object:5800` | `20261204T143852-c83f0ab8c61a` | 1 | 56 |
| `Audit_Normalized_Report:5974` | `20261204T144431-2b9688d24e68` | 6 | 52 |
| `Audit_Rebased_Report:6068` | `20261204T144834-32e03c2f1f4c` | 1 | 6 |
| `Audit_Report:6079` | `20261204T144935-4c636d820f12` | 1 | 3 |

The review accepted both report-policy repairs on the combined source at
`1baf057332437fc705c4084de89a4efcb883f2e4`. The full-domain selections
cover the bounded and raw policies, the dependency scanners, their mixed
representation proof and the three report audit entry points.
[Independent review](https://github.com/berkeleynerd/silver/blob/2969d3d30fd42ac55a545c2cae6d626a9dd1f53b/docs/reviews/review-procedure-report-repairs-1baf057332.md)

The next focused native selector is `--unit silver_library_reports.adb`.
Its managed run `20261204T145213-0f0542e9e5ee` started on the recorded
report body with two workers on CPUs 0–1. The separate historical native
workspace is preparing `--unit silver_output_profile.adb` on CPUs 2–3.
The report projection and library callers, complete compiler/runtime and
Lean/source assurance, and final application and regression replay remain open.

## Alt-Ergo memory exits in the selected contracts

Ten Alt-Ergo attempts returned allocator errors during four successful helper
checks. Linux run `20261204T151041-0b25336660a4` exported the original Why3
queries on one worker. The query bytes, timeout salt, solver arguments and
solver hash reproduce all ten original wrapper cache keys. Each key retrieves
the captured error response from that helper's time window. The export ran no
solver. [Attribution manifest](solver-attribution.json) · [Original inputs, queries, responses and export log](solver-attribution.tar.gz)

| Helper | Ada location in `silver_library_reports.adb` | Alt-Ergo memory exits | Valid sibling |
| --- | --- | ---: | --- |
| `Audit_Normalized_Report` | Assertion at 6046:23 | 4 | Z3 |
| `Dependencies_OK` | Invariant preservation at 2450:33 and 2452:23, loop variant at 2454:31 | 3 | CVC5 and Z3 |
| `Mixed_Dependencies_From` | Postcondition at 5528:16 | 2 | Z3 |
| `Mixed_Object` | Postcondition at 5806:16 | 1 | CVC5 and Z3 |

Three branches of the assertion at 6046:23 have the same normalized sibling
step count. The manifest gives their exact Why3 goals and all three possible
raw check-tree paths for each. All ten attempts have an identified source
obligation and a valid sibling in the original selected proof.

## Containing-unit recovery

At 15:43 UTC both original containing-unit launchers and their GNATprove
descendants had exited. The managed ledgers end during flow analysis and
proof, before a terminal event. The report workspace retained 723 files and
the Output_Profile workspace retained 389 files, including original Why3
queries and sessions. Both archives were read back and verified before reuse.
The managed retry IDs are `20261204T154719-ad2191908a6e` for the report
unit and `20261204T154716-549810d370d8` for Output_Profile. Their prepared
tool descriptions, options and all 2,692 and 2,691 respective input hashes
match the original captures. [Original ledgers, archive inventories and retry identities](../native-containing-recovery/recovery.json)

## Report containing-unit result

The Linux retry at `dc66332f3a` finished successfully on December 4 at
17:40:06 UTC. GNATprove discharged 393 flow checks and 3,726 proof checks
across 288 entities. The managed elapsed time was 6,755.66 seconds with two
workers on CPUs 0–1. All 84 changed declaration and body entries in the
inventory map to a standalone owner with SPARK status `all`. All 120 Why3
session roots written during this run carry their proved marker.
[Managed events](../native-containing-recovery/20261204T154719-ad2191908a6e/events.jsonl.gz) · [Raw SPARK report](../native-containing-recovery/20261204T154719-ad2191908a6e/silver_library_reports.spark.gz) · [Owner coverage](../native-containing-recovery/20261204T154719-ad2191908a6e/owned.json.gz) · [Why3 sessions](../native-containing-recovery/20261204T154719-ad2191908a6e/terminal-why3-sessions.json.gz)

The final SPARK trees record two Alt-Ergo timeouts and three Z3 memory
exits. Each of these five nodes has a valid sibling. The live sampler
separately retained 115 distinct solver inputs. It found 23 Alt-Ergo and
three Z3 allocator responses under their exact wrapper cache keys.
For each of these 26 responses, the associated terminal root was proved
and every candidate unsuccessful attempt by that solver under the root had
a valid sibling. Some transformed leaves share a root and the query alone
does not identify a unique leaf. The two counts describe different records.
[Terminal attempt trees](../native-containing-recovery/20261204T154719-ad2191908a6e/portfolio.json.gz) · [Queries, responses, cache keys and root receipts](../native-containing-recovery/20261204T154719-ad2191908a6e/sampled-memory-attempts.tar.gz)

The host archive contains 913 hash-verified members. The retained inventory
records every path and digest. After joining the eight evidence and review
commits through `ddce6cffe3`, the native preflight reproduced all 2,692
input hashes and all 12 tool descriptors. The projection wrapper,
`Check_Proof_Evidence`, catalogue and Output_Profile containing-unit results
and the complete native and Lean assurance checks were pending at this
checkpoint. [Archive inventory](../native-containing-recovery/20261204T154719-ad2191908a6e/task-workspace.json.gz) · [Input comparison](../native-containing-recovery/20261204T154719-ad2191908a6e/governed-inputs-after-join.json.gz)
