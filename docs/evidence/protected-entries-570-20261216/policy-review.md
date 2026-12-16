# Independent review of protected entry evidence

2026-12-16 · [PR #576](https://github.com/berkeleynerd/silver/pull/576) · #570 and #573

I reviewed [9079377f19cea04c8e9b77c6701ee743175edc9a](https://github.com/berkeleynerd/silver/tree/9079377f19cea04c8e9b77c6701ee743175edc9a)
against `9dfe91205c1a3ceb4521c5891562d009d2c5e8f4`. I found no
blocking defect in the native entry gate or its capacity estimates.
**The independent Python audit at this pin needs three corrections.**
All three involve inherited checks now exercised by entry programs. The
examples are static counterexamples. I saw no genuine output exhibiting
these defects.

## Findings for the independent audit

1. **Premature malformed footer.** Insert `GG EK_END_MARKER extra` before
   the proper footer in both ALI copies of either unit.
   [Python lines 1107–1110](https://github.com/berkeleynerd/silver/blob/9079377f19cea04c8e9b77c6701ee743175edc9a/scripts/check_evidence.py#L1107-L1110)
   count only exact copies of the last tuple. The extra row then escapes
   the graph comparisons. The native reader rejects the first marker
   with a third field. Reject the marker kind anywhere before the last
   row and test both units with matching phase copies.
2. **Advisory names affect the Effects requirement.** In `overwrite2`,
   change the entry's warning and its matching SARIF text to
   `initialization of "Bad__Name" has no effect`. The
   [Python classifier](https://github.com/berkeleynerd/silver/blob/9079377f19cea04c8e9b77c6701ee743175edc9a/scripts/check_evidence.py#L1276-L1283)
   also allows trailing underscores and names longer than 4,096 bytes
   in the initialization and unused-variable templates. Its specification
   check folds the entire no-effect message. Match the native name grammar
   and length, and preserve the declaration's exact spelling and template
   for the no-effect message. See `src/silver_library_reports.adb` lines
   1755–1776, 1834–1839 and 2218–2234. This matters because an accepted
   flow warning removes the action's own Effects claim.
3. **Non-ASCII owner substitution.** In `mailbox2`, replace the letter
   `k` of `Protected_Example.Gate.Take` with the Kelvin sign U+212A in
   the entity and corresponding SARIF logical owner. Python lowercases
   both spellings to the same name at lines 1304–1318. The native fold
   at `src/silver_library_reports.adb` lines 1375–1389 is ASCII only.
   Require ASCII before folding the entity and the selected Why theory,
   short name and module at lines 1192–1195 and 1254–1255. Leave the
   existing allowance for UTF-8 absolute dependency paths intact.

## Source, producer and capacity

- The [driver](https://github.com/berkeleynerd/silver/blob/9079377f19cea04c8e9b77c6701ee743175edc9a/src/silver.adb#L825-L850)
  tries the finite analysis first. Both original introducers must be
  entry-free there. Task admission checks the second declaration and
  completion, resolves the private Boolean before locals, and requires
  both actions to have a worker. Two one-call loops then give one entry
  caller in either order. The task route excludes other acquisition
  paths. A single procedure may still have two workers. The driver
  retains the packed author bytes, indexed project and configuration,
  checks the package, Main and library evidence and rechecks source
  snapshots across proof and build before publication.
- [Native ALI checks](https://github.com/berkeleynerd/silver/blob/9079377f19cea04c8e9b77c6701ee743175edc9a/src/silver_static_task_evidence.adb#L68-L497)
  recover the keyword at the saved specification offset with the same
  lexical operations as admission. For arbitrary paired inputs I traced
  equality through simultaneous EOF, selected header order, release,
  common specification checksum, direct-before-lock checks and the
  complete row census. The globals scanner reuses field six. Reaching
  its final state requires freshly reading the owner kind, count and
  any required target. Extra suffix words fail. Main needs an empty
  entry-call set. The package needs five owner rows and one queue row.
  A queue row also fails on the procedure-only route.
- In the [Linux cases](https://github.com/berkeleynerd/silver/tree/9079377f19cea04c8e9b77c6701ee743175edc9a/docs/evidence/protected-entries-570-20261216),
  `mailbox2` uses `protected_example__gateT__take` for the direct and
  locking target and `protected_example__gate__take` for the queue and
  sole caller's entry set. The two-caller failure also has queue operand
  zero. The worker identity carries the distinction. `keyword2` reverses
  caller order and uses the escaped Why short name for Check. The
  [pinned translator](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-subprograms.adb#L4683-L4699)
  assumes the barrier in entry-body work. The mailbox Why definition
  reads Pending in that assumption and owns the range check at body
  line 14, column 28. Silver checks scalar safety over the full cell
  domains independently. The bare barrier has no separate success VC.
- The native policy requires the worker ceiling and nontermination
  witnesses, exact per-owner claims and direct target dependencies.
  Action advisories leave caller references intact. The Python audit
  additionally compares the selected Why work, SARIF and summary.
  The driver replay removes an entry AoRTE claim and a queue row in
  both phases. The tests exercise real and mutated records, exclusions
  and bounded persistence. Silence and thread counts cannot show service.
- The shared source bound gives queue, action and worker words of at
  most 996, 997 and 1,326 bytes using the #547 name inequalities. Legal
  identifiers exclude doubled underscores and trailing underscores.
  Lowercase source spellings, separators and uppercase type suffixes
  distinguish the selected roles. Eight 4,112-byte word payloads use
  32,896 bytes before record overhead. The #547 projected report terms
  still total 86,946,959 bytes per report, leaving 181,488,497 bytes.
  The entry introduces no formal, worker, arithmetic site or new owner.
  The one-place queue reuses the caller's task record. Under the recorded
  x86-64 layout, `s-tposen.ads` lines 260–275 add four eight-byte fields
  to the 112-byte common protection record. With at most 315 scalar
  fields this gives `144 + 8D ≤ 2,664` bytes plus the 16-byte barrier
  and action table. The saved event object has 152 bytes for the gate,
  16 for the table and 3,504 per worker.

## Limits and review record

The [trusted boundary](https://github.com/berkeleynerd/silver/blob/9079377f19cea04c8e9b77c6701ee743175edc9a/docs/trusted-boundary.md#static-task-boundary)
requires stable original-job inputs, authentic producer observations,
faithful translation and legitimate eliminations. Selected graph rows
and cross-unit checksums alone cannot authenticate a whole transplant
with identical topology. The readers do not independently interpret
the complete Why barrier formula. Runtime exclusion, wakeup, stack
sufficiency and other resources remain environmental premises.

A separate question concerned warm compiler verification. I recommend
private, byte-identical copies of the matching #418 session directories
and solver replies, with no shared inodes, links, previous reports or
rewritten session inputs. The sampled Read_Form XML points to the
relative `../silver_output_profile__read_form.gnat-json` file. Check
the other relative paths, tool and policy identities and copy digests.
The [full-run policy](https://github.com/berkeleynerd/silver/blob/9079377f19cea04c8e9b77c6701ee743175edc9a/development.md#proof-loop-and-validation)
allows GNATprove to match cached work while forcing analysis and fresh
coverage and provenance audits. This can help if regenerated input
bytes change but some goals still match. Savings remain uncertain.

The lead selected GPT-6.3 Astra at maximum effort. Static review took
about ten minutes, 02:40–02:50 UTC on December 16. The live backend, effective effort,
token totals and billing were unavailable for independent confirmation.
I ran no build, test or proof and changed no source or evidence inputs.
The #573 Lean comparison, integrated validation, later repairs and the
overall merge decision are separate.
