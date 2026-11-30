# Native type-reader span repair for #416

Commit `7febe95accc53ada7eb8729f05824bb6e84ede78` adds five verified success facts to the native parser. Its private parent is `2b85e2654a`. Every tracked compiler source and script on that parent matches the integrated policy checkpoint `a74d5e6d0d`. Restoring the five original postconditions reconstructs both baseline files byte for byte. Each original postcondition is the exact new `Runtime` expression. The additional `Static` clauses use SPARK's proof-only assertion level. [Contract comparison](contract-comparison.json)

## The eight original obligations

The earlier 30-second containing-unit run discharged 697 flow and 5,186 of 5,194 proof checks over 298 entities. Six remaining checks converted `Type_First` to a positive `Cursor` at three standard-type comparisons in each array declaration reader. The other two required a nonempty right-hand name span at `Equal_Name` in the function and procedure parameter steps. The isolated canonical 60-second `Array_Declaration_Model` probe still left its three conversions unresolved after 2,246.569 seconds. CVC5 and Alt-Ergo reported timeouts and Z3 reported out of memory at all three roots. [Containing-unit report](../../bounded-library-packages-416-20261127/native-continuation/README.md) · [60-second probe](../native-60-second-helper-probes/README.md) · [Timeout semantics](../native-performance-diagnosis/timeout-semantics.md)

The former `Read_Reference` postcondition bounded the returned end against the input position. It allowed a successful result at input zero and a result ending at the first nontrivia character. For example, on `" A"` at position 1, a hypothetical unqualified reference with `First = 1` and `After = 2` satisfies the former `Read_Reference` postcondition. The executable reader skips the space and returns the actual name span from 2 to 3. The new postcondition exposes this strict progress beyond leading trivia.

* `Read_Reference` returns failure for input zero. On success its first identifier ends after `Trivia_End (Text, Position)`. A qualified return ends after the additional dot and member name. The positive-position conjunct guards the `Trivia_End` cursor conversion.
* `Scalar_Type_At` returns a successful reference's `After`. Its new postcondition exports positive input and progress beyond `Skip_At (Text, Position)`, whose existing contract identifies the same trivia end. `Array_Type_At` reaches a successful lookup only after excluding a zero skipped position, which excludes zero input.
* `Function_Type_At` inherits the scalar span on its integer branch and consumes a Boolean token after the skipped start on its Boolean branch. `Formal_Type_At` inherits that span on its scalar/Boolean branch. Its named-array branch obtains progress from the existing `Name_After` contract.
* In both parameter steps the existing guards imply positive `Start` and `Value.After` before `Equal_Name`. The formal reader now gives the precise remaining precondition, `Skip_At (Text, Start) < Value.After`.
* In the array declarations a successful named-type lookup establishes positive `Named_First`. In the anonymous case a successful scalar reader establishes positive `Type_First`, and a successful Boolean token requires positive input. If the type mark fails, the token readers propagate zero and the existing initialization-position guard returns the invalid state before the hiding comparisons.

These implications apply to every successful return. Their declared inputs include zero cursor positions and the forms of invalid parser state allowed by `Valid_State`. The unchanged reader bodies handle absent, malformed and truncated names and trailing trivia through their existing failure paths.

## Canonical complete-helper evidence

Each managed Linux x86-64 run selected the whole declaration with `dev.py prove --subprogram`. Every native report independently contains one named entity with `all` SPARK coverage, `PROGRESS_PROOF`, `STOP_REASON_NONE`, and proved termination. All reported flow and proof rows have severity `info`. The reports retain ordinary callee-contract dependencies and tool advisories. Their skipped flow/proof and `pragma_assume` lists are empty. Each selector used the canonical level 2, CVC5/Z3/Alt-Ergo, 60-second policy and the existing isolated focused cache.

| Helper | Flow | Proof | Managed seconds | Report and input recheck |
| --- | ---: | ---: | ---: | --- |
| `Read_Reference` | 2 | 15 | 26.933 | [20261128T132352-65b08417db99](20261128T132352-65b08417db99/summary.json) |
| `Scalar_Type_At` | 2 | 23 | 72.938 | [20261128T132449-175ef3507534](20261128T132449-175ef3507534/summary.json) |
| `Array_Type_At` | 2 | 13 | 55.612 | [20261128T132605-01a764cc10ab](20261128T132605-01a764cc10ab/summary.json) |
| `Function_Type_At` | 2 | 17 | 89.192 | [20261128T132704-2bc848f93b99](20261128T132704-2bc848f93b99/summary.json) |
| `Formal_Type_At` | 2 | 10 | 48.255 | [20261128T132836-5235291d8ba9](20261128T132836-5235291d8ba9/summary.json) |
| `Parameter_Step` | 2 | 19 | 89.309 | [20261128T133311-3885e3ef3e7f](20261128T133311-3885e3ef3e7f/summary.json) |
| `Procedure_Parameter_Step` | 2 | 20 | 92.974 | [20261128T133448-d27a293d30aa](20261128T133448-d27a293d30aa/summary.json) |
| `Array_Declaration_Model` | 2 | 60 | 725.575 | [20261128T133629-a8002cbc0511](20261128T133629-a8002cbc0511/summary.json) |
| `Array_Declaration_At` | 2 | 64 | 849.127 | [20261128T134843-746c008fca14](20261128T134843-746c008fca14/summary.json) |

The nine whole subprograms passed **18 flow and 241 proof checks**. All eight original obligations are individually mapped by file location and rule in the four caller summaries. Each run independently rehashed all 2,671 captured inputs and 12 tool binaries. The nine input manifests match. All 45 retained compressed event streams, logs and reports round-trip to their recorded content hashes. The five reader runs used working source bytes that exactly match the subsequent source commit. The four caller runs used those committed bytes. The prior containing-unit record keeps its original 30-second policy and captures 56 passing names from its 58-name inventory. The remaining two inventory names and both additional parameter callers are covered here.

## Measured verification cost

The two previously unresolved parameter preconditions now have Z3 proof fragments with reported maximum times of 0.047 and 0.051 seconds. The complete parameter helpers took 89.309 and 92.974 seconds. The corresponding raw SPARK timing counters record 22.327 and 23.789 seconds in Why3 `inline_trivial`, 12.573 and 13.444 seconds in `remove_unused`, and 10.475 and 11.136 seconds in `schedule_vcs`. These internal counters can overlap and can include cached attempts.

The repaired array model took 725.575 seconds with six workers. Z3 proved its three original range checks, with a maximum reported fragment time under 0.151 seconds at each. The fresh SPARK report records 280.851 seconds in `inline_trivial`, 148.043 seconds in `remove_unused` and 75.873 seconds in scheduling. Its generated GNAT-Why input was 18,342,837 bytes. The earlier isolated 60-second probe used two workers and a new cache. Those differences limit comparisons of total wall time. The new reports establish exactly which obligations now discharge on the stronger contracts.

## Model and review

The focused Lean module `Silver.NativeTypeSpanContracts` established the five corresponding success implications across the bounded cursor and parser domains, including the interpreted reference reader. The fresh focused audit checked 20,202 declarations in 36.394 seconds. Its captured inputs include the previous native headers. The authoritative source/header/pin checkpoint on the final native bytes is pending at this focused boundary. [Model evidence](../native-span-correspondence/20261128T133053-1229f798b48d/input-recheck.json)

An independent GPT-6 Astra Max reviewer accepted exact diff `2b85e2654a..7febe95acc` with no findings. The reviewer independently reconstructed the five original posts, confirmed the rest of both files and the scalar body byte for byte, checked the full-domain reader and caller arguments, and audited the five reader packets plus the first parameter packet. That review rehashed 30 compressed artifacts and 147 source/project inputs. Actual reviewer model `gpt-6-astra` and effort `max` matched the selection, with a measured 277-second review window. The reviewer reported token and billed-cost measurements unavailable.

The selected contract-design setting was GPT-6 Astra Max. Matching turn metadata reports `gpt-6.2-astra` and `max` for the implementing agent. The nine sequential managed proof durations sum to 2,049.915 seconds. This sum covers native focused commands and excludes review, Lean, queue time and the subsequent full compiler checkpoint.
The [round accounting](round-accounting.json) records the implementing thread’s cumulative token counter at this boundary. Monetary cost was unavailable.

The same independent reviewer accepted all nine terminal packets after rehashing the 15 artifacts for the remaining three callers. The review checked the six array conversion rows and the procedure parameter comparison individually, in addition to the previously checked function parameter comparison. Its final review window, including the cache assessment below, ran from 14:01:27 to 14:06:10 UTC (283 seconds).

## Full compiler launch and solver-cache provenance

Full Linux audit `20261128T140741-60c556e533e0` entered the native tool phase at 14:07:49 UTC on the frozen two-file source repair. The managed runner requested its automatic allocation and received six workers on CPUs 2–7. The authoritative Lean source job held CPUs 0–1. The canonical `--full` snapshot captured 2,671 inputs and recorded `sessions_present=false` and `cache_entries_present=true`. The initial primary integration at `395a8840be` matches the private tracked compiler sources, scripts, project files and Alire manifest.

The ordinary full solver-cache destination was initially absent. The reviewer examined the installed file-cache wrapper and cleared a one-time copy of successful raw Z3 solver responses from the quiescent, canonical 60-second focused cache. The installed wrapper hashes the timeout salt, generated input bytes and relevant command arguments. It omits the cache address and temporary final filename from the key. It can hash a solver identity sidecar when present. The installed Z3 has no such sidecar, so exact current solver identity was separately checked against every managed donor writer.

All ten canonical donor runs used the same toolchain, wrapper configuration and option marker. These include the historical unsuccessful 60-second model and the nine repaired helpers. Relative to the successful runs, the historical input manifest differs only for the two repaired Ada files. The same native wrapper will generate each full-run key for its current proof task.

The terminal donor contained 6,373 committed or temporary files. The seed selected 2,239 opaque 40-hex keys whose unmodified values begin with a single SMT `unsat` answer and Z3 statistics, contain `:rlimit-count`, and contain no other SMT answer or error. Each byte-for-byte copy occupies a different inode from its donor. This seeds 1,532,642 bytes. The other 4,134 entries stayed in the donor, including whole-gnatwhy3 JSON, other solver outputs, negatives and temporary files. Rehashes of the entire donor before and after copying match, and the new full-cache entries match their original keys and content. [Seed provenance](solver-seed.json) · [Complete donor inventory and selected keys](solver-seed-manifest.json.gz)

GNATprove regenerates the complete obligations, sessions and reports in its normal full namespace. The launch establishes the initial cache/source state. Its terminal coverage, results, applicability and observed performance belong to the full-run packet.

## Interrupted full compiler audit

Run `20261128T140741-60c556e533e0` is classified as interrupted. Its raw ledger ends at native-tool phase start. The managing processes had disappeared by 15:00:23 UTC. At 15:04:44 the last known orphan solver was gone, and the registry subsequently showed zero of eight workers reserved. The command exit, cause and final auditor result are unknown. [Run observations and release](20261128T140741-60c556e533e0/monitor-observation.md)

The 30 retained reports cover 30 of the 81 expected compiler units. Their 295 flow and 3,445 proof rows include six unresolved checks in the driver. Seven further compiler flow warnings concern overwritten outputs. Thirteen advisory records fall outside the existing compiler auditor's permitted origins. All 428 archived members, 2,671 prepared inputs, 12 binaries and 154 tracked inputs at the private and integrated source commits were independently verified. The accompanying diagnosis maps each source location to the next whole-helper selection. [Diagnosis and canonical selections](20261128T140741-60c556e533e0/diagnosis.md) · [Complete partial packet](20261128T140741-60c556e533e0/partial-run-packet.tar.gz) · [Independent verification](20261128T140741-60c556e533e0/independent-partial-verification.json)

The subsequent six-file repair addresses these driver and arithmetic findings. Five complete native unit checks passed on its final bytes. [Driver repair and evidence](../native-driver-repair/README.md)
