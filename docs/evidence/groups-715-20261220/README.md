# Counting opening parentheses on longer originals

**[Research #715](https://github.com/berkeleynerd/silver/issues/715) · Linux x86-64 · 2026-12-20**

A malformed original can exhaust a count that a balanced expression
of the same size cannot reach. The [private #708 reader](../native-positions-708-20261220/README.md)
raised 34 range errors at four sites, including 19 on complete Main
inputs. With the counts tied to the private physical bound, the same
reads returned the expected results. The production reader rejects
those long files at its existing size check. Production remains at
4,096 bytes.

## What broke

[Three builds](copies.py) use the production sources, the refined #708
sources and a copy of the latter with three declarations changed.
Only the executable probes add [a test entry point](openings.adb)
and a wrapper to reach the private delimiter scanner. Each case runs
in a new process. The harness catches `Constraint_Error` and prints
the location. The Ada compiler uses `-gnat2022 -gnata -gnato`.
Proof copies omit both probes.

| Count | First failing run in a direct call | First failing sequence in Main | Private file and line | Failures |
| --- | ---: | --- | --- | ---: |
| Additional scalar groups | 4,097 | 4,098 before the integer initializer | silver_scalar_expressions.adb 249 | 8 |
| Leading groups | 4,097 | 4,098 before the relation | silver_output_profile.adb 821 | 11 |
| Nested groups | 4,097 | 4,097 **after** `if (1 + ` | silver_output_profile.adb 823 | 7 |
| String expression depth | — | 4,098 in the String declaration or output argument | silver_output_profile.adb 2635 | 8 |

The direct count starts at zero. The scalar and relation readers
consume the first open before scanning the rest. Once the group
scanner has reached an ordinary operand, further opens increase
`Nested`. The String reader counts from the first open, with room
for 4,097 in the earlier private depth field. Hence different paths
reach the same failure mode at different lengths.

The [original trials](observe.py) and [extra nested trials](nested.py)
supply 78 comparisons and 218 process calls. Direct helpers receive
only inputs in their declared domains. The complete reader sees both
sizes. Every balanced example at 4,096 bytes passed in all three builds.
At 4,265 the two private builds accepted the balanced examples and the
production control rejected them. All five ungrouped examples passed.
The repaired reader rejected every malformed Main. Mixed runs also
distinguish the leading and subsequent opens. The samples establish
the first failing **counts on these paths**, without a claim of minimal
file length or coverage of the entire grammar.

## Why the count fits

The repaired `Opening_Run.Additional` and the two counters of
`Group_Cursor` use the 4,265-byte fixture bound. The repaired depth
uses `Literal_Position`, including one past the last byte. No operand,
operator, table or decoded value capacity increased. This guard is
specific to the experiment.

* The [scanner](../../../src/silver_scalar_expressions.adb#L230-L252)
  charges an additional open only when its cursor advances. The
  accumulated count stays strictly below the resulting position.
* The [delimiter reader](../../../src/silver_output_profile.adb#L784-L882)
  keeps the sum of both counts below every active position. A successful
  step moves past at least one byte.
* The [String reader](../../../src/silver_output_profile.adb#L2528-L2661)
  keeps depth below the active position. A new open requires a
  successful token read.

[The Lean experiment](lean.py) generates full byte certificates for
the private scalar specification and body and adapts the existing
[opening proof](../../../proof/Silver/ScalarPrecedenceOpeningSource.lean).
The checked declarations include the record, headers, contracts and
recursive model expression. The native postcondition supplies the
executable connection. [The additional lemmas](Count.lean) prove the
scanner inequality for an arbitrary natural bound, specialize it to
the private interpretation and give arithmetic for a step past a byte.
The scanner correspondence assumes the interpreted calls and correct
symbol reader. Its grouping result retains the leaf-reader hypothesis.
The arithmetic for leading, nested and String counts alone gives no
source correspondence for those readers. Machine ranges and intermediate
sums still need proof for a different representation.

The fresh private audit checked 17,338 declarations in 103 Silver
modules with only `propext`, `Classical.choice` and `Quot.sound`.
It used the [checked #667 cache](../public-table-705-20261220/retained/README.md)
and fresh certificates, opening proof and audit module. There was
no new production build or complete Lean check.

## Replay

From this checkout with assertions enabled, use Python 3.11 or later.

```bash
p="$PWD/docs/evidence/groups-715-20261220"
python3 -B "$p/check.py"
```

[The offline check](check.py) regenerates private sources and original
inputs, checks expected results and locations and reuses the [#708
report checks](../native-positions-708-20261220/audit.py) on selected
SPARK reports, SARIF, totals and Why3 sessions. It also regenerates the
two Lean files, checks their hashes and verifies 103 distinct module
names including the three fresh modules in the recorded audit. It
does not reconstruct the import closure offline. It rejects a changed proof flag and an incorrect acceptance.
[The collector](pack.py) checks live journal hashes, original artifacts
and trial logs when packing [the archive](records.json.xz). Installed
tools, executable identities, host paths and the live import tree need
the original host for revalidation.

For new experiments use a matching configured Linux checkout as R and
the retained import checkout as STAGE. Inspect managed availability
first. The scripts bind to the recorded CPUs, use a 64 MiB native
stack and require fresh directories. Use each scope only once per lab.

```bash
set -euo pipefail
export R STAGE
export BIN="$STAGE/.tools/linux-x86_64/lean/bin/lean"
export CACHE="$STAGE/.silver/linux-x86_64/proof/.lake/build/lib/lean"
lab=$(mktemp -d)
for b in before control after; do bash "$p/native.sh" "$lab/$b" "$b" build; done
bash "$p/native.sh" "$lab/test" after test
bash "$p/nested.sh" "$lab/nested"
for k in model openings mark markmodel groups expression group tail at; do
  bash "$p/focus.sh" "$lab/$k" after "$k"
done
for k in relation indexed call; do bash "$p/callers.sh" "$lab/$k" "$k"; done
bash "$p/lean.sh" "$lab/lean"
```

The initial builds and tests used four workers on CPUs 4–7 in the
configured regression checkout. The added nested tests and focused
proofs used two on 2–3 in the mailbox-regression-421 checkout at
`d34b71aa4a`. Three host scripts there have older hashes, listed in
[the replay](check.py). The runner, selected prover options, private
sources and report checks are independently identifiable. Lean used
two threads on 0–1 in local-input-661 with the stage cache. The native
runs use [the private project](../public-table-705-20261220/native/probe.gpr)
and the compiler's level 2 options with a 60-second timeout and 4,000 MiB
per prover. These are focused experiments. They cannot replace compiler
assurance or establish that a larger application will be proved.

## Results and limits

All 35 flow and 274 proof checks passed across 12 selected subprograms,
with 1,221 proof branches and 1,316 valid Why3 leaves. The warning counts
are repeated per run, 12 for each scalar selection and 131 for each
profile selection, covering recursive contracts and numeric variants.
The reported checks include no suppressed obligations. Times include
the shared allocation. The tool column counts the native tool phase.

| Selection | Run | Managed s | Tool s | Flow | Proof | Leaves |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `control` | `20261220T151009-171e987a45dc` | 15.07 | 3.13 | — | — | — |
| `before` | `20261220T150944-cc1a5f8a0d13` | 15.34 | 3.12 | — | — | — |
| `after` | `20261220T151035-71365c44f788` | 14.73 | 3.09 | — | — | — |
| `test` | `20261220T151101-439c738e99b7` | 15.78 | 3.85 | — | — | — |
| `nested` | `20261220T151531-283f6f884eef` | 24.81 | 0.32 | — | — | — |
| `Openings_Model` | `20261220T151608-21fbe6e4163c` | 27.68 | 4.01 | 2 | 10 | 28 |
| `Read_Openings` | `20261220T151647-61a2397d886a` | 19.66 | 5.95 | 2 | 19 | 66 |
| `Group_Mark_Step` | `20261220T151719-9c0239cc0725` | 46.64 | 33.45 | 3 | 35 | 118 |
| `Group_Mark_Model` | `20261220T151819-05ba785a1b9f` | 48.01 | 24.69 | 2 | 6 | 17 |
| `Group_Contains` | `20261220T151919-c4402c13ba5f` | 38.77 | 25.43 | 2 | 15 | 57 |
| `Expression_Step` | `20261220T152018-74fd90c10195` | 114.17 | 100.61 | 2 | 23 | 96 |
| `Read_Group` | `20261220T152225-9450a6bf9e6a` | 71.16 | 57.85 | 2 | 14 | 84 |
| `Relation_Operand_At` | `20261220T152348-2d1eed028429` | 198.64 | 185.08 | 6 | 33 | 170 |
| `Expression_Tail` | `20261220T152719-8ba473ab3ce6` | 83.77 | 71.09 | 2 | 15 | 87 |
| `Expression_At` | `20261220T152854-baff676e4b13` | 216.80 | 193.17 | 2 | 39 | 267 |
| `Indexed_At` | `20261220T153315-b61d82b9a1b7` | 165.58 | 153.00 | 7 | 36 | 168 |
| `Read_User_Call` | `20261220T153612-e4be29ac5338` | 138.07 | 125.46 | 3 | 29 | 158 |
| `lean` | `20261220T151854-7e46c8f1ad93` | 550.49 | 537.38 | — | — | — |

The first uncovered step for a general reader is the complete
interpretation of the changed profile state and its lexical imports.
These trials use selected contracts, with no whole-reader validation,
proof of all malformed inputs across the grammar, or assurance of the
combined private driver. In particular, the [#712 driver](../driver-712-20261220/README.md)
tested its own earlier copies. The opening repair is separate.

## Review

Independent review of `ce1072a521` against `8c3f471dda` cleared the
evidence. The packet and both planning files matched byte for byte at
`3f602e5bca` after adding #712's review record to the base. The reviewer
reproduced the archive, compared 661 scratch files, all observations
and all twelve focused reports. Each failure site had a corresponding
discharged range check. The reviewer separately matched all 103 audited
modules against the import closure. The offline checks above now specify
exactly what they test.

| Assignment | Work and cost |
| --- | --- |
| Lead | Private sources, tests, focused inspections, certificates and replay from about 14:58 to 15:43 UTC, shared with other research. See the managed durations above. |
| Sequencing, GPT-6.3 Astra Extra High selected | Identified opening counts and name bounds as separate obstacles for #715 and #716. About 50 seconds. |
| Independent review, GPT-6.3 Astra Max selected | About 150 seconds on CPU 3, read-only. No builds or prover jobs. |

Runtime model and effort telemetry, token counts and cost were unavailable.
