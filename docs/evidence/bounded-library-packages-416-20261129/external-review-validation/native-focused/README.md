# PR #424 repaired native contracts and name controls

Linux x86_64, 2026-11-29, frozen source commit `dbc1cfc3fc`. The owner's
“Proceed” authorization supersedes the earlier no-new-proofs boundary. This
packet establishes the focused native contracts and bounded application controls
for #416 / #437. It does **not** establish the outstanding complete native audit
or Lean/source assurance. No native source or contract changed in this stream.

Against reviewed `f6b7e22223`, the native changes are exactly the nine additional
case-insensitive runtime filename exclusions in `Package_Name_Allowed`, their
comments, and the matching catalogue text/fields. The original `src/` snapshot
is retained in [original-src.tar.gz](original-src.tar.gz). Existing complete-audit
sessions and cache remain in their original namespaces; these focused runs use
the separate existing `focused/97769bfda44bef44` policy namespace.

## Accepted complete focused coverage

Every listed run used `scripts/dev.py prove`, the normal final policy (level 2,
CVC5/Z3/Alt-Ergo, 60 seconds), eight automatic workers on CPUs 0–7, and a
16,777,216-byte soft stack limit. Each selector covers its complete helper;
no failing-line restriction was used. All selected entities have `all` coverage,
`PROGRESS_PROOF` / `STOP_REASON_NONE`, informational flow/proof rows, empty
skip lists and no `pragma Assume`. Ordinary modular assumption dependencies are
retained in the raw reports. Every current policy classification is
`final-policy`.

| Complete selection | Run (prefix `20261129T`) | Entities | Flow | Proof | Managed seconds | Outer seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `Package_Name_Allowed`, `silver_output_profile.adb:7935` | `195455-1b116f6e02c2` | 1 | 2 | 138 | 101.339 | 104.207 |
| `Package_Spec_At`, `silver_output_profile.adb:8600` | `195639-9f43d34923c4` | 1 | 9 | 36 | 218.278 | 221.177 |
| `Analyze_Application`, `silver_output_profile.adb:9609` | `200020-dea1bea37ec7` | 1 | 5 | 25 | 100.050 | 103.052 |
| `Analyze_Model`, `silver_output_profile.ads:120` | `200430-65b8c0b9a2df` | 1 | 2 | 0 | 23.152 | 26.384 |
| `Analyze`, `silver_output_profile.ads:123` | `200457-421ae2d307ef` | 1 | 2 | 6 | 29.369 | 32.305 |
| `Is_Application_Member`, `silver_output_profile.ads:137` | `200529-f85c59bbd190` | 1 | 2 | 0 | 22.747 | 25.543 |
| `Accepts_Application`, `silver_output_profile.ads:139` | `200554-f22b386441d8` | 1 | 2 | 1 | 23.501 | 26.346 |
| Whole `silver_catalogue.adb` unit | `200621-6523ddf01d62` | 8 | 6 | 27 | 52.878 | 55.674 |

The coverage map follows the actual call chain:
`Package_Name_Allowed` → `Package_Spec_At` → `Analyze_Application` →
`Analyze_Model`/`Analyze` → `Is_Application_Member`/`Accepts_Application`.
The catalogue containing unit covers all eight owned entities, including
`Export`, `Export_Rules`, `Bytes`, token and construct/composition exporters.
The total is 15 selected entities, 30 flow checks and 233 proof checks.

`Package_Name_Allowed` retains its arbitrary `String` / typed `Name_Span` domain,
including invalid/empty/non-one-based inputs. `Package_Spec_At` retains its
one-based, nonempty bounded source precondition and arbitrary typed metadata.
`Analyze_Application` and the public wrappers retain their unrestricted typed
Bundle domains and executable rejection paths. Existing name-reader callee
contracts were unchanged; no stronger precondition or weakened postcondition
was introduced. The containing catalogue unit verifies the changed literal
uses and their callers.

Every run's 2,671 prepared inputs and twelve tool binaries were independently
rehashed after completion with no mismatch. Per-run summaries include owned
entities, source locations, flow/proof counts, progress, skips, assumption
counts, diagnostics, policy options, allocation and actual outer exit. The
compressed run packets retain original managed events/input maps, raw reports,
SARIF and logs. [summary.json](summary.json) provides the complete coverage map.

## Retained failed selection

Run `20261129T200203-e48fb66e80ad` remains **failed**. Selecting the expression
body at `silver_output_profile.adb:9648` produced two proved flow checks, but the
owned entity's report location is the public declaration at
`silver_output_profile.ads:120`. The runner correctly rejected the requested
body location with `no fully analyzed entity at the requested focused selection`.
Managed elapsed was 22.380 seconds; actual outer elapsed was 25.120 seconds.
That tool result is distinct from accepted focused evidence. The queue stopped,
the exact cause/next selector was recorded in its existing diagnostic, and the
lead authorized the minimal declaration-selector correction. No source, contract,
audit rule or solver option changed. The successful declaration selection above
supplies accepted coverage; the original failed reports/logs remain retained.

## Bounded post-repair application controls

Managed local build `20261129T200811-e3e3ea746996` passed with eight workers on
CPUs 0–7: 7.353 managed / 10.592 outer seconds. Controls run
`20261129T200822-aee6ca6e484e` then passed all 43 cases with one worker on CPU 0:
67.703 managed / 70.650 outer seconds. Serial controls deliberately use one
worker; no proof policy was reduced. A live sample of eight GNATprove/descendant
processes and all their threads confirmed CPU 0 and a 16,777,216-byte soft stack.

The original diagnostic's fixture and script were reused with the repaired local
compiler. Each of `Calendar`, `Text_IO`, `Directio`, `Ioexcept`, `Machcode`,
`Sequenio`, `Unchconv`, `Unchdeal` and `Interfac` was checked in original, lowercase,
uppercase and alternating-case forms: all 36 rejected admission with exit 2 and
created no application workspace. These are explicit Silver/toolchain filename
limits. They do not claim that the names are illegal Ada.

`Counter`, `Direct_IO`, `IO_Exceptions`, `Machine_Code`, `Sequential_IO`,
`Unchecked_Conversion` and `Unchecked_Deallocation` retained the original fixture
source bytes. Each passed admission, application proof/report audit, build and
execution, with exact output ` 9` followed by LF. The generated workspace's
original sources matched its fixture. All 56 retained producer-report artifacts
were decompressed and matched to their recorded raw hashes.

Compiler SHA-256 before and after was
`754354388c8fa64ef8c52b4afaa79a010cb68a2fd3227a94d50f5fe8ad649063`.
All 2,671 build inputs, 290 declared control inputs and both runs' twelve tool
binaries were independently rehashed without mismatch. The
[control summary](application-controls/summary.json),
[per-case results](application-controls/results.json) and its compressed packet
retain exact inputs, source/binary/tool identities, terminal outputs, original
probe, adapted probe and allocation sample. These fresh controls leave the
pre-repair diagnostic failures unchanged and do not replace universal assurance.

## Handoff

At 20:09:32 UTC the control command exited 0. The immediate managed status check
reported no active runs and zero reserved workers; the lead was notified to start
Lean while evidence retention continued. No complete native audit was launched. The [prepared full-native command](full-native-preparation.json) names the actual warm successful60-second session namespace and ordinary solver cache; it is preparation only.
No further compiler/proof/build/test computation follows this checkpoint from
this stream. Review and complete native/Lean/source validation remain outstanding.

Selected routine setting: GPT-6.1 Sol / High per the lead's brief. Actual live
model/effort and team token/cost measurements were not independently confirmed.
The live harness goal was null; CLI memory was not updated.
