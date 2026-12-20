# Keyboard input/Obtain a Y or N response

**Excluded from Silver: terminal control.** A line-based prompt can test an exact one-byte answer after LF. The task also needs stale keystrokes flushed and an immediate response without Enter.

## Language surface recorded by this assessment

Characters and loops.

## External effects

- **terminal control** (not allowed): The task needs unbuffered, immediate keystroke reads with no Enter key, and flushing of pending key-presses, which is raw-terminal behavior.
- **standard input** (allowed): The Y or N response comes from the keyboard as input characters, read repeatedly until a valid one arrives.
- **console output** (allowed): A prompt asking for Y or N is shown.

Initially assessed on 2026-10-15 against page revision 414914 of the [task](https://rosettacode.org/wiki/Keyboard_input/Obtain_a_Y_or_N_response) by claude-sonnet-5-5 at medium effort, escalated from claude-haiku-5-5; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-19 by Codex through targeted source review; see the [review record](../../../assessment-line-input-20261219.md#keyboard-input).
