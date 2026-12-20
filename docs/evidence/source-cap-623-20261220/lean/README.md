# Finite-source Lean experiment for #623

The [replay](replay.py) checks isolated copies of 21 post-#661 modules
and [seven extra witness theorems](FiniteWitness.lean). Nothing here is a
production language, implementation or assurance change. The question is
which proofs can work for every finite length and where the old source
ceiling did real logical work.

## What was proved

- **Null Main.** Remove the ceiling from both declarative membership and
  recognition. Keep nonempty input, the alphabet and the token grammar.
  The existing lexical recursion on the remaining input and the induction
  over tokens still work. Cursor bounds use the actual length plus the
  one-past-end position. For every natural number `n`, `unbounded` produces
  an original byte list longer than `n` accepted by the indexed recognizer
  with `automaticDischarge = some true`. It prepends spaces to a concrete
  accepted Main and proves preservation by induction. The unchanged
  `Semantics.admitted_assurance` also covers every member, all initial
  states and all modeled executions in this grammar.
- **Three units.** `Fits` requires all three texts to be nonempty. Exact
  packing concatenates the original lists without padding or separators.
  One-based half-open positions lie inside the used bytes plus the end
  position. Every finite nonempty triple is valid, every selected text is
  recovered exactly, and their lengths sum to the actual pool length.
  These proofs still use the three existing roles. They establish storage
  and identity, leaving package grammar, a varying number of units, native
  storage and the prover and compiler input bindings open.
- **Guarded argument output.** Deleting the source bound loses the
  implication from the consumed literal length to the runtime domain.
  An executable token walk now counts only the decoded default, leading
  and trailing String payloads. `payloadBytes_eq` proves agreement with
  the declarative event trace by induction on successful parses. The
  original decimal and decoration checks give
  `capacity + leading.length + trailing.length = valueLimit`. Hence
  `guard_iff` proves the new aggregate value check is equivalent on
  parsed, alphabet-valid nonempty input to the default fitting the
  specified capacity. `guarded_extension` proves preservation of every
  formerly admitted input of that grammar. The old 4,096 premise occurs
  there only to state the inclusion. Value and output domains stay at
  4,096. Keeping the default within capacity preserves the proved
  behavior on missing input. No general limit on all literals across a
  larger application follows from this particular template.
- **Range discharge.** `obligations_refine_uniform` can use
  `capacity_exact` directly. Both actual range schemas refine the two
  existing conservative schemas. Their largest sum remains 12,288,
  below the 32,767 lower guarantee for Integer. `guarded_discharge` gets
  the program from accepted text and proves discharge for every such
  source. It uses the existing mathematical decision procedure.

No membership predicate reads solver results. Stage 03 rechecks the
unchanged general source lexer and declaration extraction modules. The
final stage reuses these checks on identical inputs. In particular, `Source.reconstructed_source_lex` still connects
reconstructed text to lexing given its certificate premises. This does
not check any new native body or discharge those premises for changed
SPARK. No generated source correspondence pins were refreshed.

The [environment audit](Audit.lean) follows type and value references
available through Lean's imported constants, including generated
declarations from Silver modules. It reaches `maxSourceLength` from all
three deliberately unchanged sibling controls, `Output.Member`,
`Named.Member` and `Arguments.Member`. None of the 18 selected roots
reaches that symbol. The guarded roots reach the separate `valueLimit`.
This is a dependency observation. The induction and semantic equivalence
theorems address the risk of a ceiling hidden under another name.
The selected `#print axioms` checks report only `propext`, `Quot.sound`
and, for some proofs, `Classical.choice`.

## Evidence and interpretation

[Inputs](pins.json), [module results and diagnostics](report.json),
[declaration ledger](declarations.tsv) and [counts](counts.json) are a
single Linux experiment. Declaration counts cover source-level definitions,
abbreviations, structures, inductives, instances and named theorems,
including the anonymous decimal instance. Generated recursors, constructors
and projection declarations do not add rows. Each row identifies the module,
local name and source line before and after. An empty stage cell predates
the declaration.

The baseline compiles every module from source. Each subsequent stage
checks imports first and reuses only earlier successes with identical
source and recursively identical dependency keys inside this replay.
The search path contains only that stage and Lean's installed libraries.
A failed module exports nothing. The first failing declaration is
recorded, its earlier declarations receive no credit for that stage and
the rest of the file and transitive importers are marked blocked. No
success relies on a recovered error. The first diagnostic of each
failed module is in `report.json`. A later error-limit message has no
independent evidential weight. The final stage must have no failed or
blocked modules.

The categories compare final source declarations with the pinned
baseline. An unchanged body may now prove a theorem about a changed
definition. Mechanical edits comprise equal-valued constant substitutions,
adjusted projections, removal of a redundant local and the matched
cursor comparison. A changed theorem statement takes priority over
a simultaneous proof change. This includes `default_domain`, which also
needed a new length argument. A rewritten proof has a textually
unchanged statement. No declarations were retired.

### Results

The baseline passed **221 theorems in 524 declarations**. The final
stage passed **230 theorems in 536 declarations**, including the two
new guarded lemmas and seven witness theorems. Of the original 221,
200 proofs remained unchanged, 13 needed mechanical edits, four
statements changed and four proofs needed substantive changes without
a statement change. No final failures remain in this selection.

| Stage | Passed theorems | Uncredited | Blocked | First failed theorem in each failed module |
| --- | ---: | ---: | ---: | --- |
| Baseline | 221 | 0 | 0 | None |
| 01 | 15 | 5 | 200 | `admitted_bounds` |
| 02 | 65 | 18 | 136 | `isMember_correspondence`, `Semantics.member_has_meaning` |
| 03 | 166 | 7 | 46 | `pack_valid`, `GuardedSemantics.member_has_meaning` |
| 04 | 166 | 16 | 37 | `pack_originals`, `default_domain` |
| 05 | 166 | 17 | 36 | `pack_padding`, `default_domain` |
| 06 | 166 | 21 | 34 | `Bundle.span_bounds`, `default_fits_capacity` |
| 07 | 193 | 13 | 15 | `Bundle.prefix_length`, `obligations_refine_uniform` |
| 08 | 193 | 15 | 13 | `Bundle.complete_budget`, `obligations_refine_uniform` |
| 09 | 230 | 0 | 0 | None |

These are 15 first-failure observations on 13 distinct theorems.
They describe this order of edits. They do not measure a minimum
number of rewrites. The declaration ledger shows when each affected
module next passed. In particular, the original
`GuardedSemantics.member_has_meaning` failed in 03 as the projection
changed. A temporary projection edit in 04 was reversed in 05 when
the value check restored the shape of the predicate. The original
proof then passed in the completed module at 07, along with the
unchanged `GuardedMain` consumers. Replacing the symbol alone in 08
left the range proof failing. The capacity argument in 09 cleared
that failure and the unchanged discharge consumers passed. A blocked
consumer has no prior success or failure attributed to that stage.

Managed run `20261220T092952-ce6d87be26b0` recorded 60 serial Lean
invocations totaling 94.091 seconds across the baseline, failed
stages and completed proof modules. The clean baseline accounted for
36.904 seconds. The largest per-process RSS was 2,385,948 KiB in
`GuardedExamples` at stage 09. The audit took a further 3.603 seconds.
These are elapsed subprocess times including polling, excluding
managed startup. The final stage uses successful predecessors and
cannot be compared with a clean build as a speed measurement.

## Scope and next checks

The 21-module closure is deliberately selected. In particular, the
three capped sibling entry points were compiled as dependencies and
controls. They need their own treatment before any generalization.
This experiment excludes the current combined language, composition
across routines or tasks, native correspondence certificates and the
external verification path. The fixed null and guarded grammars do not
cover the full current Silver language. The mathematical procedures
establish neither solver completion nor completeness of GNATprove's
generated obligations. No production cost estimate follows from this
sample.

For #89 and #90, implement and relate input-sized native storage,
end positions, value checks and the actual scanner to the corresponding
models, including the other grammars and their callers. Measure the cost
of repeated list traversal before choosing a native representation.
#88 and #91 still need to preserve original inputs through reporting,
verification and build, account for all obligations and establish
automatic completion under explicit tool assumptions. #92 requires
an integrated production change and #94 requires validation and review.
The experiment leaves #93 and deferred #119 untouched.

## Replay on Linux

Use a configured checkout with the pinned proof bytes, Lean installation,
Python 3, Git and a working managed tool environment. Start in this
evidence directory. Set `SILVER_ROOT` to the checkout root and choose
two permitted, reserved guest CPUs. The recorded mask was 0–1.
The working directory below is new and lies outside the proof inputs.

```sh
evidence=$(pwd -P)
cd "$SILVER_ROOT"
python3 -B scripts/dev.py paths
python3 -B scripts/dev.py runs status --task '#623'
tree=$PWD
lean=$tree/.tools/linux-x86_64/lean/bin/lean
scratch=$(mktemp -d)
out=$scratch/run
taskset -c 0-1 python3 -B scripts/dev.py tool --task '#623' --jobs 2 \
  --workspace "$out" --input "$evidence" --input "$tree/proof/Silver" \
  --input "$lean" -- python3 -B "$evidence/replay.py" "$tree" "$lean" "$out"
diff -u "$evidence/counts.json" "$out/counts.json"
diff -u "$evidence/declarations.tsv" "$out/declarations.tsv"
```

The recorded run used the managed wrapper at `90c2caa25f`, the Lean
installation available at `ac4519e3a9` and the source closure at
`23c14e91a9`. The replay accepts a single checkout with the matching
input and executable hashes. It does not use the installed Silver
proof cache. Native toolchain configuration is needed only by the
wrapper. Timings and memory vary by host. Lean runs one module at a
time with two workers and an 8,192 MB Lean allocation limit. The
harness polls process RSS every 50 ms and stops a process at 9,000,000
KiB. This sampled guard does not guarantee a hard physical peak.

An initial wrapper lacked a configured native toolchain. A separate
pilot imposed a 10,000,000,000 byte virtual address limit and Lean
aborted during thread creation at baseline `OutputRuntime`. Removing
that artificial address-space limit while retaining the memory guards
allowed a fresh clean baseline to complete. A subsequent pilot found
GNU patch absent. The replay instead uses Git to apply the deltas in
the scratch directory. These setup failures contribute no proof
failures to the recorded measurement.
