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

## Validation in progress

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
of selected sources and evidence. These observations apply to the
specified builds. The complete compiler, Lean, regression and independent
review checkpoint is pending.
