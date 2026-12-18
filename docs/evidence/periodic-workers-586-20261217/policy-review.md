# Independent periodic report and ALI review for #420 and #589

**Disposition at `493712dde1aa94aecd8eadd0249102a48153a45f`.** Keep the
combined-reference correspondence item open for #589. The independent
auditor changes at this pin resolve both ALI findings from my original
review of `a901d71c70302ba15305044bc22b655d3e546627`. I found one small
remaining Why mutation gap. The lead has taken both open items. This is
a focused Linux x86-64 review against
`41843ea1b70f489bac6294a0186ce6b3fb9e9937`. It makes no overall merge
or integrated validation claim.

## Findings

1. **High priority for source correspondence.** The native worker has
   one reference array per claim. In `src/silver_library_reports.adb`
   lines 1216–1228, 2759–2771, 2903–2927 and 3062–3081, each such array
   must be nonempty. Each target and predicate must be permitted and
   fresh. A nonempty set must contain Effects for the sole action and
   all five time operations. Every touched target needs exactly Effects
   under an Effects claim and both Effects and AoRTE under an AoRTE
   claim. None has a runtime postcondition. Other owners have no
   permitted references on this route.

   In `proof/Silver/StaticTaskReferences.lean` lines 94–100 and 250–322,
   the decision and its equivalence concern the action projection.
   Lines 398–405 and 464–481 include the periodic permission and
   completeness clauses as fixed source text. `PeriodicPolicy.lean`
   lines 85–157 checks the separate table of 15 external edges including
   their claim keys. `StaticTaskProjection.lean` lines 29–57 combines
   two inputs already separated. I could see why the checks agree
   mathematically. The target classes are disjoint and the two claim
   roles occur once each, so their required lists have six and twelve
   cells respectively. I found no native disagreement, but the existing
   Lean results do not establish this step from the combined array.

   For Oracle lines 26–27, relate the native decisions on an arbitrary
   decoded list to the two projections with the same originating claim.
   Start with clear sets, allow arbitrary interleaving, and account for
   duplicates, disallowed owners, empty lists and omitted targets in
   either class. In particular a list containing all five external
   Effects references but no action fails the native completeness
   clause. A list containing just the action fails it too. Preserve the
   existing untimed case and use the equivalence where the decoded
   driver forms its flags. The common JSON and raw/string refinement
   remain separate SPARK obligations.

2. **Low priority for altered Why evidence.** In
   `scripts/check_evidence.py` lines 1271–1288 and 1372 the captured
   check identifiers are decimal strings. With the retained
   `protected_example__producerTK.gnat-json`, rewriting only the
   addition label from `GP_Check:0:` to `GP_Check:01:` leaves seven
   distinct strings but aliases identifier 1 on Seconds. The retained
   GNAT2Why source `why-gen-expr.adb` lines 4277–4282 renders an integer
   with width one. The observed identifiers are 0 through 6. Accept
   `(0|[1-9][0-9]*)` in the identifier position and include this
   negative control. This is a static diagnosis of a malformed input.
   I found no such spelling in the genuine sample.

3. **Resolved in source at `493712dde1`.** At the original review pin,
   removing every package row whose third word was the worker let
   `GG EK_MAX_QUEUE_LENGTH protected_example__producerTK 0` and
   `GG EK_PROTECTED_INSTANCE protected_example__producerTK DEFAULT_PRIO`
   escape the independent census. Main also missed a worker-named
   `EK_GLOBALS` row whose kind was `E_PROCEDURE`. Lines 1224–1239 now
   remove only the already checked worker direct-call row and check
   Main by both worker name and task kind. I reviewed
   `tests/test_static_task_evidence.py`'s
   `test_periodic_unexpected_worker_rows`. It inserts each extra row in
   both phases and expects both auditors to reject it. The earlier
   passing test log predates this test.

## Checked correspondence and evidence

- The worker declaration has distinct ceiling and nontermination
  slots. Slots 3–7 use the Milliseconds selector, first minus, Seconds
  selector, second minus and plus in that order. The native
  `Application_Check_Site` and list checks distinguish specification
  and body, status, owner, rule, message and reported and checked sites.
  `Timed.check_iff` and `original_sites` account for exact multiplicity
  and the five original offsets. The external entities map to
  `a-reatim.ads` column 13, lines 73, 77, 69, 127 and 130. Their
  declarations do not contribute application coverage or local claims.
  The ordinary shared entity, coverage and flow checks still apply.
- I compared the grouped ALI logic in `PeriodicAli*.lean` with
  `src/silver_static_task_evidence.adb` lines 298–475, 498–565 and
  582–652. The worker instance, six distinct direct targets, sole
  Milliseconds proof dependency, protected acquisition, proper and
  refined effects and clock metadata agree with the retained package
  ALI at lines 113–124 and 503–508. The selected groups permit set
  reordering while retaining multiplicity and the worker record order.
  The ordinary, entry and periodic paths still share the phase and
  unit checks. The 40-field buffer exceeds the 39-field worker globals
  layout. Later words still reach the entry scanner after saturation.
  The capacity calculation reviewed in `capacity.md` gives 87,746,735
  bytes per projected report under the stated producer assumptions,
  within the existing 268,435,456-byte buffer.
- I recomputed all 26 SHA-256 entries in `product2/verified.json`
  against retained `program-2gznuI` and the staged sample. The three
  original units also matched the files in that workspace byte for
  byte. I inspected the package entities, coverage, assumptions, proof
  rows and ALI and Why data. The expression start can precede its
  operator by several lines in `split.log`. The checker at
  `06744235e4` uses the original start for the location label, the
  actual operator for the check label, the expected shape and
  assertion kind, one Clock before the loop and one acquisition in it.
  `why-check.log` records five passing tests at that pin, managed run
  `20261217T013239-05d4e37823aa`. The genuine producer packet and
  unguarded failure exercise the policy. They cannot establish the
  universal discharge guarantee.
- `lead-lean2.log` records focused policy success at `511458f2b1`.
  `ali-09.log` records a focused graph success. These are partial
  checks. No conclusion here relies on provisional profile inputs or
  a pending integrated proof. Runtime service qualification, the
  header and original reader, final delivery joins and validation on
  the final tree remain separate.

## Review record

Selected GPT-6.3 Astra, Max. Runtime confirmation, exact usage and cost
were unavailable. First clock observation 2026-12-17 01:37:52 UTC.
Recorded 2026-12-17 01:45:34 UTC, about 8 minutes later. No build, test, proof,
process intervention, GitHub action or worktree edit. Only this
coordination report was written.
