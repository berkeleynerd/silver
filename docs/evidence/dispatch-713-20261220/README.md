# Recovering Main's declaration choices from admission

[Issue #713](https://github.com/berkeleynerd/silver/issues/713) closes
[the open premise in #705](../public-table-705-20261220/lean/README.md#remaining-premise)
for the [four 66-token templates](../declaration-702-20261220/lean/Defining.lean#L219-L256).
Each has one subtype, a local procedure named `Update` or `Step` with
one `in out Small` formal named `X` or `Sum`, and a scalar named `Value`.
[Layout](../public-table-705-20261220/lean/Gaps.lean#L16-L31) permits
independent changes to whitespace and comments at every boundary, including
the trailing gap. It checks the original alphabet, token boundaries and
folded spellings.

## Results

* [selectedRemaining](Bridge713.lean#L11-L32) derives the exact universal
  [Remaining](../public-table-705-20261220/lean/Bridge.lean#L8-L12)
  condition from a chosen compilation and layout. [remaining](Bridge713.lean#L34-L38)
  supplies that compilation from the original physical admission result.
* [admittedTable](Bridge713.lean#L42-L51) retains the chosen compilation's
  [source assurance](../../../proof/Silver/ScalarInitializerSingleSourceAssurance.lean#L39-L60),
  the physical text bound, every declaration tag and the public table.
  The procedure owns exactly formal 1. The table uses the original defining
  spans, the actual formal type fields, input-output mode and the scan's
  completed effects.
* [publicTransport](Bridge713.lean#L54-L61) takes two layouts of the same
  template, equal raw token lists and a separate successful admission for
  each file. It proves that both public tables contain the corresponding
  defining occurrences. Each one-based start changes by the difference
  between the two sums of preceding gaps, including the gap before that
  occurrence. The counts and slices agree byte for byte, including case.

Both inputs remain independent originals. The theorem leaves each file's
computed type and effects in its own table. It gives no equality of all
computed fields, admission of an edited file from its predecessor, or reuse
of a proof report after an edit. Production admission still entails the
[text bound](../../../proof/Silver/RecursiveBridge.lean#L87-L89) and its
[4,096-byte limit](../../../proof/Silver/Admission.lean#L103). The
isolated result establishes neither general Silver layout invariance nor
admission above the current limit.

## How the walk is forced

The indices below count consumed tokens. A cursor points just before the
next gap. The production readers skip that gap on the original byte list.

| Cursor | Evidence from the selected scan |
| --- | --- |
| 12 to 21 | [The first choice](../public-table-705-20261220/lean/Bridge.lean#L14-L34) and [the subtype reader](../public-table-705-20261220/lean/Small.lean#L201-L214) fix the successor. The initial procedure and array type tables stay empty. |
| 21 to 32 | [FirstDispatch](FirstDispatch.lean) excludes function, type and object fallbacks at the reserved word `procedure`. [HeaderCursor](HeaderCursor.lean) derives the single scalar binding, empty local declaration list and exact entry to the body. |
| 32 to 37 | [Lexemes](Lexemes713.lean), [IntegerLeaves](IntegerLeaves713.lean) and [FormalUse](FormalUse713.lean) connect tokens to the production operand grammar and scalar lookup. [Guard](Guard713.lean) reads the strict comparison with 9, excludes a competing `<=` and stops at `then`. |
| 37 to 45 | [Increment](Increment713.lean) recognizes the grouped addition. [Assignment](Assignment713.lean) proves the installed formal hides competing operations, selects scalar assignment and consumes the terminator. |
| 45 to 51 | [Rank](Rank713.lean) and [Control](Control713.lean) follow the ranked reader. A failed rank test produces zero. The admitted branch therefore used the actual child. The scan stops at `end if` and then at the procedure's `end`. [Procedure](Procedure713.lean) uses the observed scan, closing name, semicolon and installation to recover the next parser state. |
| 51 to 57 | [ValueObject](ValueObject713.lean) excludes Boolean, array and text readings and identifies the actual scalar initializer. [Walk](Walk713.lean) recovers the successful Main `begin` test. |

The [walk](../../../proof/Silver/ScalarInitializerMainSequence.lean#L22-L31)
supplies a real step at each non-begin position. To discharge the
universal successor condition, [procedureSuffix](Walk713.lean#L62-L92)
also handles any other procedure witness. All such successors agree on
the parser, facts and function prefix. The only possibly differing local
procedure table is absent from the inputs to
[Program.choose](../../../proof/Silver/ScalarInitializerMainWalk.lean#L33-L49).
Thus the object choice from the actual path holds at every such successor.
The final cursor proof uses each successor's own successful object read.

## Linux replay

From a configured checkout with a matching production cache, inspect the
managed summary and use an unused output directory. The recorded allocation
was CPUs 0–1 with two Lean threads. Follow the current
[resource guidance](../../../AGENTS.md) when selecting the allocation.

```sh
python3 -B scripts/dev.py runs status
python3 -B docs/evidence/public-table-705-20261220/retained/audit.py
export R=$PWD
export BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
export CACHE=$PWD/.silver/linux-x86_64/proof/.lake/build/lib/lean
work=$(mktemp -d)
bash docs/evidence/dispatch-713-20261220/check.sh "$work/replay"
```

The [driver](replay.py) starts with an empty private directory. It links
only production `.olean`, `.olean.private` and `.olean.server` imports,
then checks the [#699 matcher](../report-match-699-20261220/lean/ReportMatch.lean),
[#702 reader](../declaration-702-20261220/lean/Defining.lean), all ten
[#705 modules](../public-table-705-20261220/lean/README.md), all fourteen
new modules and the [project audit](../../../proof/Silver/AxiomAudit.lean).
It enables warnings as errors and prints the three main signatures and
their logical dependencies before auditing every imported Silver module.

On 2026-12-20, managed run `20261220T151547-5171484d2624` completed in
124.62 seconds on Linux x86-64 using Lean 4.34.1. The fourteen new
modules contain 92 named theorems. The [receipt](receipt.txt) matches
the original run log byte for byte. The audit covered 209,892 declarations
in 1,597 Silver modules. The only logical foundations were `propext`,
`Classical.choice` and `Quot.sound`. The same list appears for each
of the three [individual theorem checks](receipt.txt#L33-L73).

The integrated check used the configured Linux runner in the
local-input-661 checkout and the matching stage cache. The [retained auditor](../public-table-705-20261220/retained/README.md)
checked 3,357 project paths and both #667 records. Its disk replay also
verified the original native reports, tool identities, Lean inputs, audit
and import directory against the retained receipt. This is a fresh private
proof check and import audit over an existing production build. The
[local tool and artifact assumptions](../../assurance.md#lean-checking-and-iteration)
still apply. Production code, proof configuration and policy are unchanged.

Earlier development used four threads on CPUs 0–3 and then two threads
on CPUs 0–1. The three managed pilot runs together took 1,474.78 seconds,
including time between focused checks. The first run failed elaboration.
Later pilots localized conversion timeouts at array declaration projections
and at the scalar assignment reader. The proofs now isolate these projections
and use explicit equalities for intermediate cursors. The fresh replay
used none of the pilot outputs.

## Review

Independent review of `609087eb9d` against `2251830f29` cleared the
universal procedure successor argument, the same-file callbacks and
the two independent admission hypotheses. The roadmap now makes the
arbitrary permitted gaps explicit. The review matched the original
receipt, 31 recorded digests, 27 fresh sources and their modules,
14 focused successes and 9,550 production cache links.

| Work | Evidence and cost |
| --- | --- |
| Private proof and replay, GPT-6.3 Astra Max selected | About 14:47–15:19 UTC. The integrated tool phase took 101.49 s. Managed totals and pilot rework appear above. |
| Lead integration | Checked all 51 declared input hashes and the receipt against the live journal and log. Only research and documentation changed relative to the original base. About 15:19–15:24 UTC, shared with #712, #715 and #716. |
| Independent review, GPT-6.3 Astra Max selected | About 110 seconds, read-only. No builds or new proof runs. |

Actual model and effort telemetry, token counts and costs were unavailable.
