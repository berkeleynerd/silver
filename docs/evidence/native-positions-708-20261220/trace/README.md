# Where the public table disappears

A wrong **procedure closing name** reached the closing check without
installing a procedure. A wrong **Main footer** allowed installation
and then left both forms and the public table empty. These observations
held at 4,096 bytes on all three builds and at 4,265 on both private
variants. All three builds stopped before the procedure header at 4,266.

| Original | Header after `)` | After closing `;` | Installed at | Direct result | After trivia |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4,096 valid | 3,954 | 4,038 | 4,038 | 4,096 | 4,097 |
| 4,096 wrong procedure name | 3,956 | 4,038 | — | 0 | — |
| 4,096 wrong Main footer | 3,952 | 4,036 | 4,036 | 0 | — |
| 4,265 valid, private | 4,123 | 4,207 | 4,207 | 4,265 | 4,266 |
| 4,265 wrong procedure name, private | 4,123 | 4,207 | — | 0 | — |
| 4,265 wrong Main footer, private | 4,123 | 4,207 | 4,207 | 0 | — |

The control stopped before the header on all three 4,265-byte originals.
The argument form always returned zero. The 4,096-byte misspellings
change token length and the amount of leading padding required to reach
the fixture size. All positions are one-based, with exclusive ends.

## Evidence and replay

[trace.py](trace.py) builds three new copies using [prepare.py](../variant/prepare.py)
and [refine.py](../refine.py). It checks the exact bytes from
[the fixture generator](../compare.py) against the archived SHA-256 and
the complete public output against the corresponding column in
[records.json.xz](../records.json.xz). It predicts stage positions from
the unique spellings in the input bytes before invoking each binary.

A test-only procedure explicitly reads both forms before running the
public adapter. [The observations](observed.json) retain these events.

* `HEADER` gives the procedure reader's entry cursor, the two procedure
  name positions, both formal positions and the returned header cursor.
* `CLOSE` gives the closing name positions and candidate cursor after
  its semicolon, before the equality test.
* `INSTALLED` reads the actual extended return object after the append.
  It gives the new cursor, table counts, formal slice start and count,
  both defining spans and mode. An assertion checks the empty effect summary.
* The form lines give the returned state position, the result of applying
  `Skip_At` to a successful position, and both table counts. Failure uses
  zero as the sentinel. An assertion checks the entire failed form table.

The checker also requires the four repeated sets of declaration events
from the two public queries at each string bound. Raw traces include
those repeats. The private logging uses Ada.Text_IO on standard error.
These are runtime observations in modified test builds with assertions
and overflow checks enabled. No proof covers the added I/O.

Run from the repository root with `R` exported as the configured checkout
and a fresh output directory. Managed Linux run `20261220T143322-bf3cc12e244f`
checked nine originals on three builds, using two workers on CPUs 2–3 and
a 65,536 KiB stack limit.

```sh
trace=docs/evidence/native-positions-708-20261220/trace
bash "$trace/run.sh" "$work/trace" "$PWD"
cmp "$trace/observed.json" "$work/trace/observed.json"
```
