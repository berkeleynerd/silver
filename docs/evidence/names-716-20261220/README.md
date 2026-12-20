# Procedure metadata with later source positions

**[Research #716](https://github.com/berkeleynerd/silver/issues/716) · Linux x86-64 · 2026-12-20**

The procedure-binding equations work with a separate text bound. Their
proofs still use **141 procedure slots and 585 formal slots**. For the
[refined #708 reader](../native-positions-708-20261220/README.md) the
position type admits 4,266, while decoded values retain the existing
4,096 limit. The experiment leaves production admission at
4,096 bytes and establishes no replacement ceiling.

## What Lean checked

[PositionMeaning](PositionMeaning.lean) and the generated
`PositionNative` use the production [typed bodies](../../../proof/Silver/ProcedureBindingsNativeExpressions.lean).
[The generator](materialize.py#L23-L45) takes the
[current equations and proofs](../../../proof/Silver/ProcedureBindingsNativeEquations.lean),
replaces the single text bound and six position bounds with a parameter
and its successor, and supplies this parameter to the affected declarations.
It imports the original lookup denotation, indexing lemma, calls and model.
The mathematical source is a list, with the first byte at position 1.
For any natural number `limit` the hypotheses retain the following domains.

* Text has length 1 through `limit`. A stored field can be zero or
  anywhere through `limit + 1`, even beyond the end of this text.
  Interval bounds, type IDs, parameter windows and pool lengths keep
  the original types. The validity theorem covers arbitrary typed active
  entries, including invalid names and empty intervals.
* The name-state test allows the sentinel pair or a nonempty in-file
  span. An active signature or formal also needs a positive start.
  Comparison requires two nonempty spans in the same text. Its result
  is equality of the two lowercase byte sequences. [The expression
  equations](PositionMeaning.lean#L12-L52) are equivalent to the three
  primitive laws, using the [existing denotations](../../../proof/Silver/NamedExpressions.lean#L392-L429)
  and the scalar emptiness body.
* The lookup query can contain zero or reversed endpoints. Both must
  be at most one past the actual text. The recursion ranges over the
  whole active prefix, including zero. [The proof](PositionMeaning.lean#L79-L145)
  recovers typing from validity, derives lookup from the evaluated
  metadata guard and keeps the runtime result bound. Both appends
  require space. Unit uses reads the direct-use sets. Appending a
  signature preserves all its effect fields.

[At 4,096](PositionMeaning.lean#L63-L76) the interpretation hypotheses
are equivalent in both directions to
[`ProcedureBindings.SourceBridge.InterpretedSource`](../../../proof/Silver/ProcedureBindingsSourceBridge.lean#L13-L15).
[At both bounds](PositionSources.lean#L114-L117), **every interpretation
satisfying the equations** has the specified results. This includes the
static equation connecting the executable lookup to its recursive
model. [The concrete Lean model](PositionMeaning.lean#L58-L60) supplies
an inhabitant for every limit. The general result remains conditional
on the [Ada interpretation and native proof premises](../../assurance.md#mechanical-proofs-and-their-correspondence).

## Private source correspondence

[The replay](materialize.py#L64-L98) regenerates the refined files and
checks their hashes against both #708's proof and executable build inputs.
Fresh kernel-checked certificates reconstruct every line of the procedure
binding, lexical and profile specifications from the private files.
The full procedure declaration and body shape, headers, expression
translations and metadata guard are rechecked in `TrialChecks`. The
[production procedure preconditions](../../../proof/Silver/ProcedureBindingsSourceChecks.lean)
differ only in the three upper bounds for text. Both storage divisions
still use `Max_Source_Length`. The profile adds one constant.

[NameChecks](PositionSources.lean#L17-L50) selects both lexical
declarations, their preconditions and both rendered expressions from
each token stream. It checks the separate cursor, position and value
ranges. The procedure body, profile body and scalar specification match
the production files byte for byte, so the corresponding certificates,
`Lowercase` expression and scalar source checks apply. The distinct
[whole-output shape](../../../proof/Silver/OutputSourceBridge.lean#L118-L155)
has no private proof here. In particular, [the return type changed](PositionSources.lean#L102-L112)
from `Capacity_Value` to `Natural` for `Literal_Length`. The
[old lexical contract](../../../proof/Silver/LexicalSourceBridge.lean#L71-L79)
and [composed lexical equations](../../../proof/Silver/ComposeLexical.lean#L18-L62)
do not cover the refined reader.

[The native comparison](obligations.py) used the retained production
run `20261220T034646-4a3831f00d92` and experimental #708 run
`20261220T142040-377da16e6c58`. For the six procedure operations and
two lexical functions, 14 flow and 65 proof records matched by entity,
rule and source locations. All ten direct assumption rows matched after
resolving entity IDs. Equal sites do not imply equal formulas or proof
attempts. Each report needs its own successful check.

The `Lookup` postcondition at [lines 100–102](../../../src/silver_procedure_bindings.ads#L100-L102)
has two successful proof branches in the private report and depends
on the `Lookup_Model` postcondition. `Equal_Name` relies on the
`Silver_Profile.Lowercase` postcondition, effects and runtime safety.
`Valid_Metadata` relies in part on `Silver_Scalars.Is_Empty` effects
and runtime safety. Those two dependencies have production records.
The focused private run did not reprove their units. The complete
private compiler, target machine arithmetic at arbitrary sizes and
automatic proof completion remain outside this evidence.

## Two originals and the next missing proof

[The fixtures](PositionSamples.lean#L15-L72) prove exact equality of the
full character lists to both included ASCII originals. They preserve
case, whitespace and the final newline. The ranges below are one-based
and exclude the endpoint.

| Original | Defining Update | Formal X | Call of Update | Guard use of X |
| --- | --- | --- | --- | --- |
| 4,096 bytes | [3929, 3935) | [3937, 3938) | [4071, 4077) | [3976, 3977) |
| 4,265 bytes | [4098, 4104) | [4106, 4107) | [4240, 4246) | [4145, 4146) |

[The model results](PositionSamples.lean#L74-L132) build the selected
table by the two appends. They check validity, equality at both uses,
lookup at definition and call, a miss on X, zero and the end cursor.
The selected table matches the [retained reader observations](receipt.txt#L15-L16)
and the adapter's empty-effects check. The Lean samples supply the
entries to the operations. Deriving that table from private admission
remains open.

The first missing argument on the formal insertion path is at
[`Procedure_Parameter_Step`](../../../src/silver_output_profile.adb#L8994-L9034).
Its private precondition permits the longer text. The [existing caller
proof](../../../proof/Silver/ProcedureDeclarationParameterLibraries.lean#L96-L146)
needs `FunctionBindings.Native.ValidText` on entry, a
[typed state](../../../proof/Silver/FunctionDeclarationRecordTypes.lean#L15-L66)
and a production `FormalType` when it appends the new entry.
[The counterexample](PositionSamples.lean#L137-L152) proves the old
text and field predicates false and excludes every old state record
carrying this table. A next focused test would derive the parameter
step on the actual private source, including lexical and type imports,
visibility, insertion and preservation of the full state contract on
success and failure. The earlier [#705 declaration walk](../public-table-705-20261220/lean/README.md)
concerns the current domain.

## Replay and cost

Use Python 3.11 or later. From this checkout run the following checks.

```sh
D=$PWD/docs/evidence/names-716-20261220
python3 -B "$D/../public-table-705-20261220/retained/audit.py"
python3 -B "$D/../native-positions-708-20261220/audit.py"
python3 -B "$D/obligations.py"
```

The last command uses [a production extract](production.json). On the
original host, regenerate it with the archived #667 directory and compare.

```sh
python3 -B "$D/obligations.py" "$RUNS/20261220T034646-4a3831f00d92/proof-evidence" | cmp - "$D/production.json"
```

For a fresh Lean replay, keep `D` absolute. Set `STAGE` to the configured
checkout containing the [retained #667 cache](../public-table-705-20261220/retained/README.md).
From a configured Linux tool host check the managed summary and select
two available CPUs. The recorded run used CPUs 2–3.

```sh
python3 -B scripts/dev.py runs status --limit 2
CPUS=2,3 STAGE="$STAGE" bash "$D/run.sh" "$(mktemp -d)"
```

[The replay](replay.py) uses [verified retained objects](environment.py),
including private and server objects. Intermediate representations for
metaprograms are checked against the #705 disk snapshot. It rebuilds the eight private modules
and the audit module with Lean 4.34.1, warnings as errors and two
threads. The [receipt](receipt.txt) records the original incremental
sequence, including discarded attempts and hashes. The fresh audit
passed for **130,785 declarations in 212 modules**, using only
`propext`, `Classical.choice` and `Quot.sound`. There was no production
Lean rebuild, independent kernel replay or fresh GNATprove run.

| Assignment | Result and rework | Time |
| --- | --- | --- |
| #716 proof and evidence, GPT-6.3 Astra Max selected | Private equations and certificates, name and caller checks, original-byte witnesses, audit. Runtime settings, token count and billing unavailable. | About 14:58–15:16 UTC. Managed run `20261220T150342-143a744c9367` took 564.19 s, including 551.40 s in the tool phase with editing and queue waits. |

The three private certificates took 71.92, 34.22 and 144.54 seconds.
The direct whole-string evaluation pilot was stopped after 76.73 seconds
at 14,247,092 KiB observed RSS. The replacement checks
`String.toList_ofList` witnesses in the kernel. A missing namespace,
an implicit argument, a capacity proof with a free variable and
deprecated rewrite notation were corrected. The final sample check
took 13.23 seconds. The [consolidated wrapper](run.sh) calls the same
preparation, compilation and audit functions as the incremental run.
The wrapper itself was syntax-checked separately.
| Lead integration | Replayed both retained audits and the comparison. Regenerated the production extract from the original run and matched it byte for byte. | About 15:16–15:20 UTC, shared with #712, #713 and #715. Live model, effort, token count and cost unconfirmed. |
| Independent review, GPT-6.3 Astra Max selected | Cleared `d5704622ee` against `5ebc23bb0a`. Checked the parameterized equations and guards, three regenerated certificates, both 31-file manifests, originals and spans, 16 receipt hashes, 212 distinct modules and the comparison using the production extract. No new builds or prover runs. | About 160 seconds. Runtime settings, tokens and cost unavailable. |
