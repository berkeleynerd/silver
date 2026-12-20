# Bounded local command input

[Owner selection](session-memory.md#2026-12-19--merge-the-adventure-study-and-implement-bounded-input) ·
[Milestone 32](https://github.com/berkeleynerd/silver/milestone/32) ·
[Parent #661](https://github.com/berkeleynerd/silver/issues/661) ·
[Language rules](../language.md#bounded-local-line-input)

## Playing Lantern Tower

Compile [the game](../samples/lantern_tower.adb) with
`silver compile samples/lantern_tower.adb`. Start the printed executable
on a terminal. The player has 24 turns to get from the Hall to the
beacon. Enter one command per line. Commands are case sensitive.
Try `go north`, `take key`, `inventory`, `unlock`, `go north`, `look`
and `go south`. Type `help` to see the list or `quit` to leave.

The game uses 3,587 of the 4,096 source bytes and none of the 63 charged
operators. It stores location, possession and lock state in three
Booleans, with a separate flag to suppress further calls at session end.
The game checks both the returned length and a static prefix, so
`look ` with a trailing space is an unknown command. Invalid and overlong
lines use a turn without changing the world. The first unsuccessful
attempt to walk north demonstrates the lock. Returning south preserves
both the key and the open door.

## Reader and caller

The [two-room study](research/local-command.md) identified a missing
read operation. The [16, 64 and 128 byte trials](evidence/local-input-663-20261219/README.md)
compared command space, source size and kernel work. The middle size
fits the 20-character alias that failed at 16. It leaves 64 additional
source bytes available compared with the largest buffer.

The [reader](../src/silver_io-input.adb) consumes a maximum of 112
one-byte attempts per call. The last attempt can still read LF after
47 excess bytes. The [postcondition](../src/silver_io-input.ads) relates
the output cells to the consumed bytes, the stop reason and the old and
new stream states. Exactly one line can succeed per call. An error
after a prefix discards the prefix. EOF during an overlong record
returns status 1, then status 2 on every later call. No later read can
consume a suffix after EOF, an error or loss of framing. Only error and
lost framing set failure exit status. Every unsuccessful result clears
the count and all 64 cells.

The [external binding](trusted-boundary.md#standard-input) can block.
The finite loop bounds limit work after replies arrive. The game reads
one local stream. It has no task I/O, network sessions, file operations,
keyboard device control or indefinite loop. The
[Rosetta assessment](../rosetta/assessment-line-input-20261219.md)
keeps those requirements separate.

## Report capacity

The [producer and projection account](report-capacity.md#retained-data-envelope)
applies to the pinned FSF producer. For each successful report the streaming
reader replaces only the immediate proof trees with empty objects. The raw
file stays intact. The fixed allowances include full-width coordinates,
including columns after tabs, record punctuation, timing keys and prover
statistics. This calculation assumes the documented producer fields and
complete evidence. It does not bound arbitrary JSON or failing reports.

Let `S` be the original source size in bytes, at most 4,096. The sole
child context excludes application packages, user routines, arrays other
than the fixed String buffers, arithmetic and general expressions. The
driver disables loop unrolling. A read consumes whole objects with the
exact types and bounds of the formals. No narrow scalar copy-back or
dynamic array length remains. The literal initializers, comparisons,
replies and loop endpoints have static sizes and ranges. Each prefix
slice has two fixed endpoints with at most a range check per endpoint.
Charge both at every source byte. This counts generated report records
separately from the larger conservative set of semantic checks in
[Lean](../proof/Silver/LocalInputChecks.lean).

At each source position allow one ineffective statement, initializer or
assignment diagnostic and one unreachable diagnostic. The producer
deduplicates flow messages across paths at the same position. In addition,
a read can yield three actual-target and three ghost-target messages.
A reply can yield four ghost-target messages. Read and reply are distinct
sites. Thus eight messages per byte cover every position, even charging
the two general diagnostics at every call. Each message contains at
most one author identifier beyond fixed text. Charge the whole source
for that identifier on every message. ASCII identifiers need no JSON
escaping. User variables introduce no separate callable entities.

| Retained Main component | Byte allowance |
| --- | ---: |
| Range records | `2 × S × 2,048` |
| Flow records with names | `8 × S × (1,024 + S)` |
| Metadata | 65,536 |
| **Total at the source limit** | **184,614,912** |

This fits the existing 268,435,456-byte Main domain. Main has one owned
entity, at most two callees and at most two claim roots. The child has
two owned entities, two imported operations and three roots. The import
unit has two entities and no roots. These all fit the existing metadata
ledger of eight entities, five owned scopes and ten roots with 24
dependency tokens each. The [reader table](../src/silver_input_reports.ads)
accounts for 17 proof records, including initialization and preservation
of four invariants, and eight flow records. Its retained allowance is
`65,536 + 17 × 2,048 + 8 × 1,024 = 108,544` bytes. The import unit needs
only the metadata allowance. Each fits 262,144 bytes. The four common
runtime reports keep their existing independent bounds. The
[capacity tests](../tests/test_capacity.py) check the arithmetic against
the configured limits.

In Linux probes a Main with 77 read sites produced 462 flow advisories
and a 206,970-byte raw report. A 4,096-byte Main with 155 prefix tests
produced 155 Main proof checks and a 248,835-byte raw report. The
corresponding child and import files measured 31,648 and 1,133 raw
bytes. These are observations before projection.

## Validation on Linux x86-64

The [first integrated session](evidence/line-input-667-20261219/interactive.txt)
waited for each reply before sending the next command. It checked a
duplicate pickup, a malformed line, an excessive line and state after
returning to the Hall. Separate runs checked turn exhaustion, input
failure and the [manifest cases](../samples/manifest.json).
The [test driver](evidence/line-input-667-20261219/play.py) takes the
absolute program workspace path printed by the Linux compiler, two
levels above the executable. It compares the Main snapshot with the
original, checks the effective proof settings and audits all seven
reports before playing.

The Linux x86-64 application check proved 27 flow and 72 proof checks.
The [reader regressions](../tests/test_line_input.py) include a
pseudo-terminal with queued data after EOF, nonblocking errors after a
prefix, a failing output device, a full 4,096-byte Main and mutations
of selected sources and evidence. The [delivery evidence](evidence/line-input-667-20261219/README.md)
covers the original sources, repairs and independent review at
`ac4519e3a9`. The complete native audit passed 24,915 checks, and
Lean audited 308,678 declarations. The reviewed test inventory covers
1,151 methods, including 240 fresh results after repairs. The
[assurance claim](assurance.md#sequential-local-input) and
[trusted boundary](trusted-boundary.md#standard-input) describe what
these checks establish.

### Review findings

The [independent review](evidence/line-input-667-20261219/README.md#independent-disposition)
confirmed the repairs on the integrated implementation. The issues link
the affected revisions to the checks that established each result.

| Finding | Verified result |
| --- | --- |
| [Catalogue coverage #674](https://github.com/berkeleynerd/silver/issues/674) | The grammar, call tokens and nine runtime files agree with the compiler catalogue. |
| [Flow and slices #675](https://github.com/berkeleynerd/silver/issues/675) | The auditor rejects a missing Main flow status and distinguishes buffer slices from qualified calls. |
| [Publication #676](https://github.com/berkeleynerd/silver/issues/676) | The generated checks, printed rows, source snapshots and executable belong to the same invocation under the [tool assumptions](trusted-boundary.md#standard-input). |
| [Source positions #677](https://github.com/berkeleynerd/silver/issues/677) | The auditor follows GNAT line numbering and checks the declaring file in both ALI phases. |
| [Report proofs #678](https://github.com/berkeleynerd/silver/issues/678) | The three formerly open obligations passed with the original contracts and prover policy. |
| [Regression selection #679](https://github.com/berkeleynerd/silver/issues/679) | The [final inventory](evidence/line-input-667-20261219/README.md#regression-on-linux-x86-64) includes the 132 cases missing from the first selection. |

## Boundaries for later work

| Unfinished form or interaction | Disposition |
| --- | --- |
| Unknown stream length, retries, cancellation and continuing after framing loss | A finite attempt count and terminal states give each returning call a bound and prevent discarded suffixes from becoming commands. An indefinite session would need a different progress and shutdown argument. The [Input loop assessment](../rosetta/assessment-line-input-20261219.md#input-loop) stays open. |
| Alternate capacities, arbitrary slices, truncated strings, CR LF decoding, Unicode and raw bytes | The fixed one-based buffer, static printable prefixes and explicit length preserve initialized padding and a direct comparison with the original read. The [width comparison](evidence/local-input-663-20261219/README.md) motivates 64 bytes. Encoding and line translation belong to a future protocol. |
| Named or aliased actuals, narrow scalars, user routines, general expressions, output of variable buffers, arguments and package compositions | Restricting each read to three distinct whole objects of exact type avoids conversions and overlapping writes. Literal replies and sequential control keep this increment within one source and one effect order. Reconsider wider composition against [the two-session workload](https://github.com/berkeleynerd/silver/issues/623). |
| Keyboard devices, task I/O, files, sockets, Telnet, SSH, concurrent sessions and persistence | One owner reads descriptor 0. A keyboard can require noncanonical device control. Concurrent readers, descriptor reuse, partial writes, blocking and durability need separate ownership and failure semantics. [Transport and filesystem research](https://github.com/berkeleynerd/silver/issues/629) covers that comparison. No transport has been selected. |
| Larger games and indefinitely many turns | The acceptance game fits the [existing application bounds](../language.md#source-and-lexical-rules). [Capacity research](https://github.com/berkeleynerd/silver/issues/623) separates missing operations from the first binding size limit before any decision to raise it. |

## Merge and additional review

[PR #673](https://github.com/berkeleynerd/silver/pull/673) merged on
2026-12-20 with the exact tree of `90c2caa25f`. Gemini Carbon High
[reviewed that head](https://github.com/berkeleynerd/silver/issues/667#issuecomment-7883625967)
against `ee9797af91`, including the reader, the linked Linux calling
convention, source correspondence and automatic discharge. The static
review found no blocker. Antigravity confirmed the Carbon High model
with high effort selected. The review took 21 minutes 28 seconds and
reported 1,530,149 input and 96,830 output tokens. Cost was unavailable.

The checked-in native probe lacks the input modes. The lead rebuilt
the separate probe against the merged sources. All 411 checks passed
in Linux run `20261220T084315-cb595b0fe6f2`. Retaining these cases in
the regular suite would make them easier to repeat.

In `20261220T084351-783ab584c251`, both checkers accepted the original
reader, imported interface and Main reports from Lantern Tower. The
Python audit rejected all 14 deliberate changes. The native report
predicates rejected 12. They accepted removal of one of eight Main
range proofs and moving both line fields of one row together. The
[producer assumption](assurance.md#sequential-local-input) requires
faithful reporting of the generated work. The independent audit
compares those rows with the original proof requests. Neither change
occurred in the actual reports.
