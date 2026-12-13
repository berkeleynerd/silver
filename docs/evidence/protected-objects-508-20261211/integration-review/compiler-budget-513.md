# Compiler proof memory for PR #513

On 2026-12-13 the owner requested a consistent higher solver limit. Changes
`7fa4007274` and `7f65cc4d1d` set `--memlimit=4000` in the
[shared compiler options](../../../../scripts/check_evidence.py) and record
the setting. The previous level 2 default was 1,000 MiB per external solver.
The 60-second timeout setting, prover portfolio, obligation and report rules,
eight-CPU host allocation and separate [application proof
command](../../../../src/silver.adb) are unchanged.

## Linux x86-64 checks

| Managed run | Scope and result |
| --- | --- |
| `20261213T140330-06213334e2ba` | Native build passed on CPUs 0, 1 and 4 in 16.811 managed seconds. |
| `20261213T140408-7e6ec15642ff` | All 153 selected tests passed on CPU 7 in 7.534 unittest seconds and 19.645 managed seconds. All 3,291 captured files matched when rechecked. |
| `20261213T140839-00799bd79bc9` | Cached complete Lean 4.34.1 check and fresh axiom audit passed in 119.047 managed seconds with two workers on CPUs 6 and 7, two threads per process and a 16,384 MiB threshold. |

The tests covered 43 managed runner methods, 27 provenance methods, 82 report
auditor methods and one native host routing method. The simulated GNATprove
commands check the actual argument list for incremental, full, cold, unit and
subprogram selections. The provenance controls reject both an implicit limit
and the old explicit limit even with matching simulated SARIF. The 153 method
IDs replace 71 earlier assignments from `20261213T010956-99a115cc9db2` and
82 from `20261213T013232-3a09a7872581` in the staged 984-method inventory.
Other staged results still require final applicability review.

For [Lean](lean-memory-refresh-513.json), only `scripts/check_evidence.py`
changed among the 3,044 captured inputs relative to
`20261213T054545-6beb9dc55f9c`. Both tool binaries, all 2,934 workspace
input hashes and all 17,584 recorded artifact hashes matched. The fresh
audit covered all 2,932 project modules and 280,676 declarations, with
only `propext`, `Classical.choice` and `Quot.sound`. It used the existing
cache without an independent kernel replay.

## Native evidence and scope

Build and focused run `20261213T140456-56a1ac929c99` shared all 2,724
prepared inputs and 12 tool identities. Compared with the running original
full audit at `245c444ac1`, one of the 156 tracked inputs changed,
`scripts/check_evidence.py`. All 12 executable hashes matched. The two
different generated units contained only checkout path changes. The local
Alire settings and 30 additional community index entries differed. The
toolchain lock and Ada sources matched.

The [earlier coverage review](native-eligibility-513.md) and
[completed report unit](README.md#final-focused-native-coverage) establish
the earlier modular checks. I rechecked the [68 selections](focused-native-513.json)
against their own retained events, report coverage, discharged rows, SARIF
commands and tool hashes. They comprise six units, 60 output-profile
subprograms and two overlapping library selections. These results retain
their 1,000 MiB setting and `different-policy` classification. The raised
ceiling changes no declared domain, premise, contract or obligation. Existing
complete checks on unchanged dependencies still establish prior discharge for
entry to integration, as in [the #416 resource change](../../bounded-library-packages-416-20261128/native-span-repair/README.md#canonical-complete-helper-evidence).

The new focused workspace `68de436393e706d3` was initialized separately from
`97769bfda44bef44`. The original full audit `20261213T032836-14d24d2ab52e`
retained CPUs 2, 3 and 5 and its existing memory policy. Earlier results
cannot establish a successful complete audit at the higher limit.

## Effective limits on the declaration reader

The focused command selected the complete `Read_Declarations` declaration at
`silver_output_profile.adb:4339` on CPUs 0, 1 and 4. Its GNATprove command
included `--memlimit=4000` and the child `gnatwhy3` received
`--memlimit 4000`. Linux reported soft and hard address-space limits of
4,194,304,000 bytes for CVC5, Z3 and Alt-Ergo. The
[process observations and selected report](focused-memory-513.json)
include sampled high-water values. Sampling did not cover every process
or the entire run. The original audit's corresponding limit was
1,048,576,000 bytes.

The earlier Why3 session recorded an Alt-Ergo timeout and two out-of-memory
results on `def'vc.193`. The focused Alt-Ergo task compared the parser's return
value with `Declarations_At` evaluated on the original state. Its output
recorded `Valid` after 208.548 seconds and 2,091,198 steps. The 60-second
configuration still gave these Linux processes a 241-second CPU guard, as
[observed previously](../../bounded-library-packages-416-20261128/native-performance-diagnosis/timeout-semantics.md).
The original full run and the focused selection have different generated
Why3 inputs. This comparison does not isolate memory as the sole cause.

The managed run finished successfully after 796.955 seconds. The SPARK
report covers exactly one entity. Its two flow and 14 proof rows agree
with SARIF by rule, source location, owner, message and multiplicity. The
text summary confirms the postcondition at `4344:27`. All 194 Why3 subgoals
were proved. For `def'vc.193`, Alt-Ergo supplied the valid result and
CVC5 and Z3 both recorded `highfailure`. Neither of those statuses establishes
a memory failure. No change to the parser, postcondition or loop invariant
was needed.

A separate review of checkpoint entry considered the earlier helper
coverage and the #416 precedent. It supports retaining completed proofs
of unchanged obligations while checking unresolved helpers under the
new setting. The review relied on the earlier modular inspection and
made no claim of final native success. GPT-6.3 Astra Max was selected for
this review (14:05:41 to 14:08:49 UTC) and for a conditional review of
the equality obligation (14:14:27 to 14:16:50 UTC). GPT-6.2 Sol Extra High
was selected for the earlier settings inventory (13:58:41 to approximately
14:03 UTC). Exact runtime model and effort, token totals and cost were
unavailable. The complete native audit under the new settings remains
a separate delivery requirement.
