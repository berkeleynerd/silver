# PR #424 complete native checkpoint

**Complete Linux native assurance passed** for the repaired native inputs in
managed run `20261129T202741-0db6075092bf`. It began on November 29 and completed
on November 30, 2026. GNATprove proved all **21,905 checks**; the strict complete
source/coverage/report/provenance auditor passed and actual outer exit was zero.
The separate Lean/source assurance and remaining delivery review are not supplied
by this native result.

The owner authorized proof execution in `dbc1cfc3fc`, after the earlier source-only
repair boundary. The [complete focused contracts and bounded name controls](../native-focused/README.md)
passed before this checkpoint; the lead then released the shared compute window
after the pure-model Lean gates. This stream made no native source, contract,
proof-policy or audit-rule change.

## Actual result and scope

| Measure | Actual result |
| --- | --- |
| Native host | Linux x86_64 |
| Complete units | 81 |
| Audited entities | 1,370: 1,290 `all`, 80 approved `spec` |
| Flow checks | 2,060, all informational/proved |
| Proof checks | 19,845, all informational/proved |
| Fresh report hashes in completed manifest | 83 |
| Skipped flow/proof checks; `pragma Assume` | None |
| Report progress/stop status | Every unit `PROGRESS_PROOF` / `STOP_REASON_NONE` |
| Actual outer exit | 0, at `2026-11-30T00:48:17.837756Z` |
| Managed elapsed | 15,632.650 seconds |
| Actual outer elapsed | 15,635.933 seconds (4 h 20 min 36 s) |
| Native-tool phase | 15,620.329 seconds |
| Strict audit phase | 7.670 seconds |
| Allocation | Eight automatic workers, CPUs 0–7 |

The approved specification-only entities are the existing 18 imports and 62
source-bound vendor declarations. The strict auditor accepted 388 limitation
notes, 6,243 trusted-math notes, seven array-initialization advisories and 37
operator-reassociation advisories under the unchanged rules. The three PR-added
library-report reassociation sites remain permitted sites; this does not imply
that all such source sites predated the PR. Ordinary modular dependencies remain
visible in the producer reports; they were not erased or treated as skipped work.

The complete audit independently includes all seven affected helper/caller
selections, each with `all` coverage: `Package_Name_Allowed` (2 flow / 138 proof),
`Package_Spec_At` (9 / 36), `Analyze_Application` (5 / 25), `Analyze_Model` (2 / 0),
`Analyze` (2 / 6), `Is_Application_Member` (2 / 0) and `Accepts_Application` (2 / 1).
The complete catalogue unit is included as well. The 27 additional proof checks
relative to the preceding native checkpoint correspond to the nine added name
comparisons. The unchanged strict policy discharged every currently required obligation; no check or assertion was suppressed.

The [summary](summary.json), [complete unit/entity inventory](unit-coverage.json)
and [affected helper rows](affected-helper-rows.json) retain exact counts, source
locations, complete coverage, skips, progress and original successful rows.
The compressed [run packet](run-packet.tar.gz) retains original managed events,
input/tool maps, native log, every final report, completed provenance, prior
reports and the durable launch/outer-exit records. No separate cold replay or
whole application suite is claimed.

## Inputs, policy and retained work

The frozen native bytes are those recorded at `dbc1cfc3fc`; the actual private
HEAD at launch was documentation commit `0acc5a1793`. At launch, all 154 tracked
native proof inputs and twelve native tool binaries matched primary
`da25f16921`. At terminal, they also matched live primary
`68608c1d6a6489e9896c2454479a2a24c9b4ddea` byte for byte.
The private installation's generated `silver_build.ads` and
`silver_image_config.ads` differ from primary only by checkout-root paths;
`silver_library_sources.ads` is byte-identical. These path differences remain
explicit in the input comparison, rather than being described as identical
complete installations. All 2,671 private proof inputs and twelve tools matched
independent terminal rehashes; intermediate stability checks also found no change.
The earlier [original source snapshot](../native-focused/original-src.tar.gz)
contains the same native source bytes.

The canonical invocation, in the existing warm native worktree, was:

```sh
ulimit -S -s 16384
taskset -c 0-7 python3 scripts/dev.py prove \
  --task 424-review-native-full --full -- \
  --subdirs=packages-416-metadata-22ba4b539f
```

It selected whole-project `--mode=all`, `--report=all`, warnings/checks as errors,
level 2, CVC5/Z3/Alt-Ergo, the normal 60-second policy and eight workers. A live
sample of 115 native descendant processes and all their threads confirmed CPU
mask 0–7 and a 16,777,216-byte soft stack. This is a bounded allocation sample,
not a peak-memory or CPU-utilization benchmark.

Reports and matching Why3 sessions reused the actual preceding successful
namespace:

```text
.silver/linux-x86_64/compiler/obj/packages-416-metadata-22ba4b539f/gnatprove
```

Its directory label is historical; the new complete manifest binds the repaired
current bytes. The ordinary compatible solver cache was:

```text
.silver/linux-x86_64/proof-cache/gnatprove/
  ea6aba21eca447a9c8473fc1c3ea0300b03a95ce919d8a326f68a67989029329
```

The captured initial state explicitly records both sessions and cache present.
No cold namespace, solver override, cache deletion or experimental-result
promotion was used. The managed runner retained all 81 prior unit reports and
companions before regenerating summaries. Their prior successful manifest,
all 83 report hashes and the four prelaunch small-artifact hashes still match.
Original successful/failed evidence packets and managed histories are preserved;
ordinary use of the matching session/cache workspace was authorized.

Observed partial session-root snapshots were retained solely as progress:
146, 151, 202 and 263 freshly rewritten Output_Profile sessions had proved roots
at their stated observation times. None of those snapshots established a
coverage percentage, runtime upper bound or accepted full audit. The completed
strict audit above supplies the complete result. The measured 4 h 20 min result
also illustrates why the preceding 75-second warm audit was unsuitable as a
prediction for processing this changed large source unit.

## Resource release and handoff

Immediately after actual outer exit zero, managed status reported no active runs
and zero reserved workers. The complete manifest and all 83 report hashes were
then checked, along with every unit's full progress, coverage, informational
flow/proof rows, empty skip lists and absence of `pragma Assume`.

Under the lead's explicit conditional handoff authority, root was notified and
`/root/424_repair_wrapper` received a follow-up to begin its already queued
isolated L4 check and agreed Lean gate sequence. The native source/tool inputs
were unchanged. This stream launched no further native proof, build or test after
this checkpoint; subsequent work was evidence retention and review preparation.

Selected routine setting: GPT-6.1 Sol / High per the lead's brief. Actual live
model/effort and whole-team token/cost measurements were not independently
confirmed. The live harness goal was null at handoff; CLI memory was not updated.
