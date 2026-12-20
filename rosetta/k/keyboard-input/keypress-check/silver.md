# Keyboard input/Keypress check

**Excluded from Silver: terminal control.** The program must return immediately if no key is pending. The line reader can block, and treating an external error as a pending-key check would disable future reads.

## External effects

- **standard input** (allowed): The task needs a non-blocking check of whether a key has been pressed on the keyboard and a read of that key. This is an interactive input device, so it is a stdin or terminal effect.
- **terminal control** (not allowed): A key press must be detected without waiting and without line buffering. That needs raw or immediate keystroke access.

Initially assessed on 2026-10-15 against page revision 409183 of the [task](https://rosettacode.org/wiki/Keyboard_input/Keypress_check) by claude-sonnet-5-5 at medium effort, escalated from claude-haiku-5-5; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-19 by Codex through targeted source review; see the [review record](../../../assessment-line-input-20261219.md#keyboard-input).
