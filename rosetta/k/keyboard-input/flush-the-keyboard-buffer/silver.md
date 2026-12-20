# Keyboard input/Flush the keyboard buffer

**Excluded from Silver: terminal control.** Draining the currently queued keys requires a way to detect when the queue becomes empty. Read_Line may wait for more bytes and stops at the first LF.

## Language surface recorded by this assessment

Loops.

## External effects

- **standard input** (allowed): Must read and discard whatever input is already buffered on standard input/keyboard, without blocking when none is available (non-blocking read of pending input).
- **terminal control** (not allowed): The task is about the keyboard device buffer and requires a non-waiting, immediate read of pending keystrokes, which is terminal input control beyond ordinary line reads.

Initially assessed on 2026-10-15 against page revision 415048 of the [task](https://rosettacode.org/wiki/Keyboard_input/Flush_the_keyboard_buffer) by claude-sonnet-5-5 at medium effort, escalated from claude-haiku-5-5; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-19 by Codex through targeted source review; see the [review record](../../../assessment-line-input-20261219.md#keyboard-input).
