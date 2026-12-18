# Metronome

**Excluded from Silver: delay, clock.** The tempo and beat pattern must be configurable, with observable high and low beats. The task permits a visual-only metronome. The fixed literal period and private protected action do not supply configurable timing or a beat display.

## Language surface recorded by this assessment

Loops, integers, enumerations, string operations and arrays.

## External effects

- **console output** (allowed): The visual beat indicator and high/low beat display can be printed as text lines in the terminal.
- **delay** (not allowed): The metronome must wait between beats to keep tempo.
- **clock** (not allowed): Beat timing needs elapsed time so the tempo stays steady and is not affected by the time spent producing output.
- **arguments** (allowed): Tempo and beat pattern must be configurable, taken from command-line arguments.

Initially assessed on 2026-10-15 against page revision 414906 of the [task](https://rosettacode.org/wiki/Metronome) by claude-sonnet-5-5 at medium effort, escalated from claude-haiku-5-5; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
