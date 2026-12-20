# Finding the defining names in an entire Main

**[Research #702](https://github.com/berkeleynerd/silver/issues/702) · Linux x86-64 · 2026-12-20**

The isolated reader located the procedure and its parameter in all six
retained source/report pairs. In the padded 64 KiB Main, **Update begins
at byte 65,369 and X at 65,377**. Both the raw and projected reports
matched. Moving a name past 4,096 bytes requires no shorter copy of
the source for this operation.

**The production limit remains 4,096 bytes.** These are five distinct
originals of one program with a guarded addition. The next question is
whether Silver's full reader exports the same positions and ownership
when the cursor bound changes. [#705](https://github.com/berkeleynerd/silver/issues/705)
proposes following those values through [the procedure table](dependencies/README.md#first-integration-dependency)
under #89 with #90. Keep the [capacity plan](../../unbounded-programs.md#eliminating-the-source-cap),
[Oracle](../../../oracle.md) and #119 deferral in force.

## What the experiment recognizes

Start with [the one-increment Main](../main-capacity-689-20261220/family.py#L2-L17).
Choose Update or Step for the procedure and X or Sum for its only
parameter. Use each spelling consistently, ignoring ASCII case. Allow
the [current lexical rules](../../../language.md#L143-L165) for whitespace
and comments before, between and after tokens, including CR, LF and EOF.
The entire alphabet check includes comments. A word or numeral must
end at a token boundary. Both characters of `:=` and `..` stay together.

The [SPARK scanner](native/src/defining.adb) tries the four templates
in order. The 66 tokens fix Main as unit owner, the procedure as its
first local procedure, and formal 1 as belonging to procedure 1.
Small precedes the procedure and Value follows it. The header specifies
`in out Small`, an Integer from 0 through 9. The experiment returns
the mode and name spans. It leaves bounds and effects to the compiler.

| One-based token | Role |
| --- | --- |
| 23, 25 | Save the procedure and parameter positions after skipping trivia |
| 27, 28 | Require `in out` |
| 34, 38, 41 | Check uses of the formal |
| 50, 59 | Check the closing name and call |
| 66 | Require the last semicolon and only trivia to EOF |

This is an exact recognizer for the four templates. Independent
admission remains necessary for production comparisons. For example,
renaming X consistently to Y produced a valid current program outside
the templates. General identifiers, other declarations, extra statements
and multiple units remain outside the experiment. The [current language](../../../language.md#L380-L391)
has no separate identifier cap beyond the source bound. The [#699
matcher](../report-match-699-20261220/native/src/spelling.ads) retains
its own 4,096-byte identifier guard. The examples use one of the
[63 charged operators](../../../language.md#L2050-L2056).

## Assurance and source identity

* **Native.** The [contract](native/src/defining.ads) defines maximal
  trivia consumption, token matching, the state after each grammar
  prefix and the complete result. GNATprove verified the loops against
  that model, including termination and checked arithmetic. A consumed
  count stays between zero and the string length. Check the remaining
  length before advancing, then save a one-based first byte and count.
  No cursor needs to represent a byte past `Integer'Last`. The native
  domain is one-based Ada Strings. No maximum-length allocation was tried.
  The executable keeps two spans and fixed-size state. Source work is
  linear for a fixed four templates, including any rescan of leading
  trivia after a failure. Ghost recursion is static. This excludes the
  caller's snapshots, the test adapter and the rest of the compiler.
* **Lean.** [The model](lean/README.md) proves the cursor scan equivalent
  to a lexical derivation for arbitrary finite byte lists. Successful
  parses have unique, ordered spans containing the correct folded bytes.
  The metadata identifies the definitions. The composed comparison agrees
  with the [#699 raw rule](../report-match-699-20261220/lean/README.md)
  given preservation of the selected field. All four [token tables](lean/tables.py)
  agree across the fixture, SPARK and Lean. We checked the control flow
  and mapping of the native contracts to Lean by inspection. There is no
  mechanical translation of Ada here.
* **Lifetime.** [Bound_Match](native/src/defining.adb#L104-L119)
  compares the entire retained producer input with the current original,
  including comment bytes and letter case. It reads the declaration
  from that current string and calls the matcher within the same call.
  No external source position or retained pointer enters the check.
  The positive tag is identical on both sides by construction. The
  caller must keep the inputs immutable, retain the actual original
  with its genuine report, and select the intended unescaped JSON field.
  The comparison cannot establish this association or the completeness
  of the producer's obligations.

## Native comparisons

[compare.py](compare.py) reuses [#699's archival checks](../report-match-699-20261220/exercise.py),
including regeneration, manifest hashes, report inventory and Update
proof endpoints. It compares the native projection to the expected bytes.
The [test adapter](native/test/run_reader.adb) reports both definitions
and runs the composed check without receiving either position. On short
admitted inputs we compare with the unchanged `Local_Procedures` table,
including its ordinal, formal slice, spans and mode. We also check the
production formal's integer kind, bounds and scalar type identifier.

| Retained runs | Source bytes | Procedure first | Formal first | Current reader |
| --- | ---: | ---: | ---: | --- |
| Base | 284 | 117 | 125 | Agrees |
| Below | 4,095 | 3,928 | 3,936 | Agrees |
| Edge | 4,096 | 3,929 | 3,937 | Agrees |
| Direct indexed and default | 4,097 | 3,930 | 3,938 | Outside admission |
| Direct default | 65,536 | 65,369 | 65,377 | Outside admission |

All twelve raw and projected comparisons passed. The unchanged application
policy also accepted the three admitted projected cases. The [49 reader
calls](results.json) include the following controls.

* A comment, closing name and call at bytes 14, 237 and 273 all passed
  the standalone spelling test. The reader selected byte **156** and
  formal byte 165. The comments between tokens in a separate 66,960-byte
  synthetic case put the definitions at 22,685 and 24,746.
* Broken declarations, inconsistent uses, a split delimiter, a missing
  final semicolon, extra tokens, a final single hyphen, and forbidden
  bytes inside comments all failed. A DEL byte inside a trailing
  comment after byte 65,536 was still detected.
* Replacing just the formal definition with Sum failed. A consistent
  rename succeeded with a fresh snapshot and failed against the old
  one. Changing a leading space to a tab or only the case of a name
  also failed the retained-byte comparison.
* The [4,095 and 4,096 byte originals](../main-capacity-689-20261220/README.md#controls)
  share an ALI checksum. Retaining the former as the producer input
  rejected the latter. Deliberately pairing the former report with
  **two copies of the latter source** passed. This illustrates why the
  [producer and coverage assumptions](../report-match-699-20261220/dependencies/README.md#what-detects-a-mismatch)
  matter. A shifted field and a different qualified name both failed.

## Replay

From this revision, Python 3.14 with assertions enabled can check the
archive offline. [audit.py](audit.py) rechecks available source hashes,
native reports, SARIF, summary, Why3 sessions, Lean receipt, the six
original pairs and expected outcomes. It rejects a deliberately removed
proof result. It does not execute the recorded binaries or rerun provers.

```sh
set -eu
D=$PWD/docs/evidence/declaration-702-20261220
printf '%s  %s\n' cdb43189af01f636dc7b853410e1a2da3ec40670c2ca31a86f13c52b29787ed1 "$D/records.json.xz" | sha256sum -c -
taskset -c 4-7 python3 -B "$D/audit.py"
taskset -c 4-7 python3 -B "$D/lean/tables.py"
```

With the original lab H, configured installations and registry REG,
[collect.py](collect.py) verifies the terminal journals and all 447
declared input entries, including the built test binaries. It regenerates
the packet with local paths normalized.

```sh
taskset -c 4-7 python3 -B "$D/collect.py" "$H" "$REG/runs" cursor-scan "$H/repacked.xz"
cmp "$D/records.json.xz" "$H/repacked.xz"
```

To reproduce the native experiment, set R to the absolute configured
Linux checkout. Use Bash, four available CPUs and fresh directories.
[Lean replay](lean/README.md#replay) uses CPUs 0–2 separately.

```bash
set -euo pipefail
D=$PWD/docs/evidence/declaration-702-20261220
export R
lab=$(mktemp -d)
(cd "$R" && taskset -c 4-7 python3 -B scripts/dev.py runs status --task '#702')
bash "$D/native/prove.sh" "$lab/proof"
bash "$D/native/build.sh" "$lab/build"
bash "$D/native/test.sh" "$lab/build" "$lab/test" 2>&1 | tee "$lab/test.log"
sed -n '/^{/,$p' "$lab/test.log" | cmp "$D/results.json" -
```

Inspect each fresh proof for completed analysis and discharge, including
the solver sessions. Times and successful prover choices may vary.

## Evidence and review

Baseline `9b96dfa268` matches the configured native checkout `ac4519e3a9`
in src, proof, tests, scripts, silver.gpr and alire.toml. The twelve
managed tool digests match [#689](../main-capacity-689-20261220/README.md#linux-trials).
The proof project contains the new reader and unchanged #699 matcher.
The harness also builds the production reader, projection and policy
probes. These are isolated checks on Linux x86-64. We reused the original
application builds. No full compiler proof, whole-language Lean audit,
production configuration change or macOS trial was undertaken.

| Final run | Managed ID | Input entries | Managed seconds | Tool seconds |
| --- | --- | ---: | ---: | ---: |
| SPARK | `20261220T132608-da2774aecaf1` | 18 | 33.387 | 22.108 |
| Build | `20261220T132700-24b445db7de8` | 179 | 14.578 | 3.224 |
| Native tests | `20261220T132816-21024b69737f` | 231 | 12.101 | 0.783 |
| Lean | `20261220T133016-0108c5a3c0dd` | 19 | 17.343 | 6.008 |

GNATprove analyzed all 17 reader and six matcher entities. The reports
have **34 flow and 163 proof checks**. All 348 reported proof branches
have valid results. The 17 Why3 sessions contain 420 proved leaf goals,
including 76 trivial leaves. Some individual attempts failed or returned
unknown. No checks were justified or skipped. The four raw warnings
are the [documented limitations](../../../scripts/check_evidence.py#L64-L68)
on recursive contracts and numeric variants for Trivia and Prefix_Of.
Separately, GPRbuild reported GNAT's `-gnatww` suggestion to use
`W'First` at [W (1)](native/src/defining.ads#L45-L50). The precondition
requires a nonempty word starting at 1. Its access and call sites proved.

Pilot `20261220T132432-0eab71efdcdb` took 62.9 seconds. One postcondition
remained unproved after the solver step limits on the expanded byte
comparison. [Caller-local Hide_Info](native/src/defining.adb#L106-L108)
lets Bound_Match use the proved Read and Matches contracts without
expanding their model bodies. The postcondition and proof options stayed
the same, including 4,000 MiB per solver. The [Lean log](lean/README.md#replay)
records the intermediate checks and corrections. The fresh audit covered
31 named reader theorems and 339 declarations across three modules.

The owner selected [this isolated work](../../session-memory.md#2026-12-20--derive-defining-names-from-the-full-original)
after #703. The three subthreads were assigned GPT-6.3 Astra Max.
Runtime confirmation of their settings, lead settings, token counts
and monetary costs were unavailable. Work began around 13:19 UTC.
The times below overlap.

| Assignment | Result | Time observed |
| --- | --- | --- |
| Lead, CPUs 4–7 | SPARK reader, comparison, integration and evidence checks | 60.1 managed seconds across the final native runs |
| Lean, CPUs 0–2 | Lexical derivation, defining spans and composed report proof | 78.6 managed seconds across five runs |
| Source trace, CPU 3 | Checked the lexical and metadata path and identified the public table dependency | About five minutes |
| Independent review, CPU 3 after the trace | Reconciled proofs, inputs, negative cases, summary and follow-up | About three minutes |

The independent reviewer checked the [native implementation](https://github.com/berkeleynerd/silver/commit/0a323ff44b8eabee9ba503d0e4bdb5da365607c1)
and [integrated evidence](https://github.com/berkeleynerd/silver/commit/3802ed69d3b3a893d6bc80513dd746af62be6370)
through the [table check and summary](https://github.com/berkeleynerd/silver/commit/f92a9ef5160ac6094cb8e1ddd5b5699c37e73180).
The reviewer independently checked the 49 cases across 37 distinct
current inputs, the four token tables and the successful prover sets
per subprogram. The reconstructed archive matched byte for byte.
The review identified the compiler suggestion and clarified that the
pilot failure concerned one postcondition with multiple branches.
Both observations are recorded above. No material blocker remained
within this scope.
