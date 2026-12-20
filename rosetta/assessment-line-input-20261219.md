# Local line input and Rosetta, 2026-12-19

[Stage issue #668](https://github.com/berkeleynerd/silver/issues/668)
maps `bounded-line-input` to catalogue entry `bounded_line_input` and the
[sequential Main rules](../language.md#bounded-local-line-input).
[Lantern Tower](../samples/lantern_tower.adb) exercises the new operation.
The [capability record](../docs/local-input.md) covers validation.
None of the five tasks below has a complete implementation in this sample.

## Input loop

[Revision 412849](i/input-loop/task.wiki) asks for words or lines until
an unknown stream runs out. Echoing is optional. A counted loop with a
flag can stop processing at EOF. For any fixed count, a stream can supply
another line after the last iteration. Also, after 112 non-LF bytes the
reader permanently stops to avoid interpreting a suffix as a new command.
A general solution still needs repetition through exhaustion and defined
processing of longer lines. Keep `stdin-lines` and `while-loops` open.

## Keyboard input

* [Flush the keyboard buffer, revision 415048](k/keyboard-input/flush-the-keyboard-buffer/task.wiki)
  asks to drain whatever is currently buffered. Reading through LF may
  leave queued bytes or wait for more input.
* [Keypress check, revision 409183](k/keyboard-input/keypress-check/task.wiki)
  needs an immediate result even with no key pressed. A descriptor error
  ends all future external reads. It cannot serve as a polling interface.
* [Obtain a Y or N response, revision 414914](k/keyboard-input/obtain-a-y-or-n-response/task.wiki)
  requires flushing old input and responding without Enter. Testing one
  character and an exact length after LF still requires the delimiter.

## Chat server

[Revision 414107](c/chat-server/task.wiki) requires simultaneous Telnet
connections, nicknames, distribution to every other connected user, and
join and leave messages. One local command stream has no session or
transport identity. The [earlier scalar worker assessment](assessment-scalar-workers-20261219.md#chat-server)
covers the separate private computation and publication example. Those
workers cannot perform this input operation. Transport, independent
sessions and broadcast remain open.
