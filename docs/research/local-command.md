# What stops the first interactive adventure?

**[Study #659](https://github.com/berkeleynerd/silver/issues/659) · Linux x86-64 · 2026-12-19**

Silver can play through the rules of a two-room adventure from a script.
It cannot ask the player for a second command. Its only application
input is an [immutable startup argument](../../src/silver_arguments.ads).
The next useful capability is [bounded line input in sequential Main](https://github.com/berkeleynerd/silver/issues/661).
The owner has yet to select that work.

## The smallest useful comparison

| What the player types | Reply | What this checks |
| --- | --- | --- |
| `look` | Hall | Initial room |
| `go north` | Moved | State change |
| `look` | Tower | The next turn sees the change |
| `jump` | Unknown | Unknown verb |
| `go south` followed by nine spaces | Too long | Reject all 17 bytes, including the valid-looking prefix |
| `look` | Tower | The next line starts cleanly and the room did not change |
| EOF | No reply | No fabricated command |

The [Silver script](../evidence/local-command-659-20261219/rooms.adb)
assigns a command and its length or simulates a reader status at each turn.
It runs the game logic. The [interactive comparison](../evidence/local-command-659-20261219/README.md)
replaces just that script with a call to an isolated Ada/SPARK reader and
imports the reader. Both produced the table above. A separate pipe test
waited for each of the first three replies before sending the next command.

The [second game](../evidence/local-command-659-20261219/key.adb) adds
two Booleans for carrying a key and unlocking the door. Walking north
initially fails. Taking the key twice gives only one key. The player
must unlock the door before moving and can return with the key.
These are single-player observations. There is no contest between players.

| Comparison | Silver script | Same dispatch with `null;` | Proposed `Silver_IO.Read_Line` | Interactive Ada/SPARK Main |
| --- | ---: | ---: | ---: | ---: |
| Two rooms | 1,952 | 1,518 | 1,551 | 1,563 |
| Inventory, key and door | 3,258 | 2,485 | 2,518 | 2,530 |
| Silver result | Built and ran | Accepted by `check` | Rejected by `check` | Rejected by `check` |

Each entry counts the original Main in bytes, including comments and
whitespace. All four forms of both games cost zero of 63 charged
operators. The no-op and proposed call differ only by that statement.
There is no read in the [operation set](../../src/silver_names.ads#L8).
The [research adapter](../evidence/local-command-659-20261219/console.adb)
adds 2,670 bytes including its specification. Combined with Main that
is 4,233 or 5,200 bytes before the existing output library. The comparison
prices it as proposed runtime work. Its external imports and contracts
are outside the application language. Silver would charge all units of
an application package against the same 4,096 bytes.

Both games use a 16-byte String, two Integers for length and status,
an active flag, a room flag and the scoped turn index. An existing
[finite loop](../../language.md#scoped-finite-for-loops) suffices for
16 turns. After a terminal outcome the remaining iterations do nothing.
Exact length and a [static slice](../../language.md#common-string-expressions)
distinguish `look` from `look ` without resizing Strings or relying
on a dynamic slice inside a condition. Neither game needs a new
loop form, player-defined subprograms or worker I/O.

## Proposed next capability

Start with one qualified procedure that sequential Main can call
repeatedly without startup arguments. Use three distinct writable objects, a
one-based buffer of known size, an exact count and a status. Require
the scalar targets to accommodate the whole return ranges. A program
can ignore a status, so the runtime must protect its own stream state.
A candidate contract based on the [observations](../evidence/local-command-659-20261219/README.md#what-the-reader-does)
would work as follows.

1. A complete LF-terminated printable ASCII line returns the exact
   payload, length and space padding. Empty input before LF is a
   successful empty line. The game decides which words it recognizes.
   Reject nonprintable bytes as a whole record. The probe passes raw
   bytes through to comparisons. A general Silver program could echo
   those bytes, breaking the [printable output guarantee](../assurance.md#output-effects-and-failure-outcomes).
2. On a malformed or overlong record, consume through LF within a
   fixed budget and return an empty result with the reason. Resume only
   after a known boundary. Evaluate 16 payload bytes and 64 one-byte
   read attempts first. The extra budget pays for finding the delimiter.
3. Preserve EOF even when it terminates excess data. Distinguish a
   partial final line from a complete command. The probe reported
   `Too long` and accepted a subsequent `look` after a zero-byte read
   on a Linux terminal. Remember EOF inside the runtime so a later
   call cannot silently restart the session.
4. On a read error or exhausted budget, return a distinct failure and
   prevent further underlying reads. Otherwise a later call could execute
   a suffix. Always blank the buffer and clear the count on failure.
   Specify process status separately. Prefer a persistent failure exit
   status for read errors and loss of framing, preserving any prior output
   failure. The probe reports those events in text only. A finite call
   count gives no time guarantee for a blocking input or output call.

**Implementation order if selected.** Define the effects and trust
boundary first, including exclusive descriptor use, signal and blocking
assumptions, and the order of reads, output and failure. Verify the
owned SPARK reader and its exact external bindings. Extend name resolution,
write and alias checks, source recognition and report accounting. Then
prove composition and automatic discharge over the entire admitted domain
and match the model to the original application, compiler and library
sources. Exercise a repeated call after each terminal outcome before
integrated native, Lean, regression and independent review.

The main cost is extending the proof of ordered effects, especially
when a program calls again after failure. The current
[iteration proof](../../proof/Silver/PredicateExecution.lean#L636-L676)
inducts over finite index lists with one fixed input and validity flag.
Its store reasoning is useful. A changing stream needs a new state
transition and consumption relation carried through branches and loops.
The reader's proved postcondition supplies bounds and padding. It does
not establish which bytes the operating system supplied or consumed.
The [Oracle](../../oracle.md) requires that correspondence and assurance
for every permitted composition before admission.

## Capacity decision

Keep the limits. The larger admitted script has 838 bytes left.
The largest sampled single `gnatwhy3` peak was 115.3 MiB. The larger game
increased Main's proof checks by three in each pair. This says little
about dense arithmetic, long call chains or many clients. The earlier
[composition study](../evidence/composition-601-20261218/README.md)
verified library workloads over 64 KiB with no interactive Main. It also
records a dense 8 KiB test stopped at a 14 GiB guard. Workload shape
matters more than a simple bytes-to-RAM ratio.

- The [packing proof](../../proof/Silver/ApplicationUnits.lean#L76-L87)
  uses span arithmetic and the [charge lemmas](../../proof/Silver/ApplicationAdmissionBudget.lean#L116-L130)
  take a remaining budget. The actual [source bound](../../proof/Silver/Admission.lean#L103)
  and [application allowance](../../proof/Silver/ApplicationAdmissionModel.lean#L92)
  are fixed. Revisiting the [shared source pool](../../src/silver_application_units.ads#L8-L15),
  cursors and [binding storage](../../src/silver_output_profile.ads#L16-L23)
  is separate from raising value, expression or output limits.
- Substituting a new size S throughout would break the conservative
  [three-length bound](../../proof/Silver/GuardedObligations.lean#L24-L81)
  at 10,923 bytes and the [two-length bound](../../proof/Silver/ComposeObligations.lean#L45-L51)
  at 16 KiB against 32,767. [Initializer geometry](../../proof/Silver/ScalarInitializerStringGeometry.lean#L82)
  also bounds a product involving binding count and source length.
  These are proof dependencies, not measured solver limits.

Stop here. Neither script reached a numeric limit. No new 8–64 KiB
trial was justified. Keep [#623](https://github.com/berkeleynerd/silver/issues/623)
open for larger representative workloads and the [capacity sequence](../../roadmap.md#unbounded-programs)
covering storage, parameterized proofs, pinned tools and validation.
Keep [#629](https://github.com/berkeleynerd/silver/issues/629) open for
transport and file semantics. After a real local interaction, size two
independent sessions with bounded queues and backpressure before choosing
a chat transport. The [scalar worker](../scalar-workers.md) still uses a
local feeder. Multiplayer ownership, delivery to peers and persistence
remain separate problems.
