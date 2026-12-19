# Bounded local command input

[Owner selection](session-memory.md#2026-12-19--merge-the-adventure-study-and-implement-bounded-input) ·
[Milestone 32](https://github.com/berkeleynerd/silver/milestone/32) ·
[Parent #661](https://github.com/berkeleynerd/silver/issues/661) ·
[Work order](../roadmap.md#near-term-feature-queue)

## Delivery target

Let one player type commands into a Silver program and receive each
reply before sending the next command. Start in the Hall with a locked
door. Try `go north`, `take key`, `inventory`, `unlock`, `go north`,
`look` and `go south`. Test that a duplicate pickup fails, a malformed
or overlong line leaves the world alone and EOF ends the interaction.
Keep the game logic in ordinary Ada/SPARK application source.

This plan follows the [two-room study](research/local-command.md).
The [current language](../language.md) remains authoritative until
implementation, verification and independent review are complete.

## Proposed form

Select a sequential Main by its sole context `with Silver_IO.Input;`.
Using a child of the existing runtime avoids reserving an ordinary
user package name. Allow the qualified call
`Silver_IO.Input.Read_Line (Line, N, Status);` on three distinct,
initialized, writable objects. Use one fixed-length, one-based String
and two full Integers. Bind the actual objects at the call site and
exclude hidden, narrow or aliased targets. Keep the unchanged 4,096-byte
application and 63-operator limits.

Cover ordered statements, nested branches and counted loops, Boolean
world state, exact count tests with static slices, and literal replies
using `Silver_IO.Put_Line`. The new context can have its own explicit
subset of the sequential rules. Preserve the other application forms.
Keep reads out of functions, user packages, procedures, startup argument
processing, protected actions and tasks. Use finite control to avoid
adding unbounded loops. No file or network API is included.

## Observable behavior to establish

Compare 16, 64 and 128 payload bytes before fixing the initial width.
Allow a further 48 byte attempts, one for LF and up to 47 for discard.
The reader owns standard input for the program. A returning one-byte
read supplies a byte, EOF or an error. Each call may block indefinitely
at the external boundary. Keep the trusted binding separate from the
verified SPARK implementation.

| Outcome | Returned value | Subsequent reads |
| --- | --- | --- |
| Complete printable line ending in LF, including empty | Exact length and printable bytes with space padding | Continue after LF |
| Excess or invalid data followed by LF within budget | Distinct reason, count zero and blank buffer | Continue after LF |
| EOF before or during a record | Report EOF or rejected partial record, never a successful prefix | Remember EOF even during discard |
| Read error, including after a prefix | Report failure, set failure exit status | No further external reads |
| Budget exhausted without a delimiter | Report lost framing, set failure exit status | No further external reads |

Clear the full result on every unsuccessful read. Preserve terminal
state even when callers ignore the status. Do not let later success
clear a prior failure. Specify the order of the first read, later
attempts, output, failure and normal return. Check short input,
nonprintable bytes, exact fit, malformed input, discarded suffixes,
terminal EOF, error after a prefix, output failure and repeat calls.
A known output flush does not prove a human received the reply.

## Acceptance

Bind admission, effects, reports and build to the same original
application and selected runtime sources. Require automatic Bronze
and Silver discharge over the whole admitted domain. Reuse checked
lexical and output results only when their hypotheses and inputs
still apply. Verify each changed helper and caller before the shared
native, Lean, regression and independent review checkpoint. Keep
ordered external traces distinct from safety, game behavior examples
and producer evidence.

[Rosetta #668](https://github.com/berkeleynerd/silver/issues/668)
will assess [Input loop](../rosetta/i/input-loop/task.wiki), keyboard
input and [Chat server](../rosetta/c/chat-server/task.wiki). A finite
session cannot alone consume an unknown stream to exhaustion or
implement a Telnet server. Record the precise support gained.
