# What R92 can establish for Main.Update

**[R92] supplies conditional calculations. Even the [284-byte base case](../family.py#L2-L18)
falls outside two of its premises.** The [October grammar] allowed object
declarations and [excluded named subtypes]. This source declares both
`Small` and a local procedure with a writable formal. The [current driver]
selects `--no-inlining` for that procedure. The observed vendor command uses
`per_check`, one worker, counterexamples and giant-step RAC enabled, and a
1,946-byte `why3.conf`. The [retained startup] requires a private driver
configuration of 2,069 bytes, [12 workers and counterexamples off], and specific
paths. Its populated identifier and type tables cannot be assumed here.

## Which inputs match?

The Linux base run was compared with Git object `f1920759b17dd328e1b8c71293002be9390d7d53`.
The [541-byte project], [six library source hashes] and [vendor gnatwhy3]
match. Recomputing the [sorted manifest] separately for GNATprove's and
GNAT's installed `adainclude` directories reproduced [both digests], each
covering 1,575 files and 17,847,599 bytes. These counts describe available
files. Each process still needs its actual load set, copies and generated
files. For example, the traced producer opened `system.ads` through a
223-byte directory plus 11 bytes for `/system.ads`. That single path exceeds
the old [conditional 188-byte path bound]. Recompute path and diagnostic
widths after relocation, including temporary and saved working directories.

## From original occurrence to proof (#202)

* The [producer] appends nodes (nonzero IDs below 2³⁰) and lists (IDs
  2³⁰ through 2³¹−1), including discarded work. Separately, each serialized
  node occurrence increments a process-wide counter through 2³¹−1. Count a
  shared child again at every emission. In the base run, `silver_io__put_line`
  used IDs 1–7,120 and `silver_io__put` continued at 7,121–13,772.
  The emitter has no established overflow trap. Check each increment
  across files and include both old and new backing arrays during growth.
* The [R92] conversion argument starts after controller creation and stops **before** the body of
  `Typing.type_mlw_file`. Its [fold] charges attribute, file-tag, synthetic
  position and call-ID operations. On the base `main__update.gnat-json`
  the 17,279-byte body plus LF has 447 node occurrences. With no variants
  or quantifiers the weight is 2,992 JSON values including keys + 2,990
  array elements and member cells + 6,683 decoded string bytes. The local
  calculation gives `128 × 12,665 = 1,621,120` potential operations.
  This uses **output** bytes. A preflight rule needs the corresponding
  source-derived producer bound, numeric and label premises, and startup
  state for this invocation. Include the [adapter snapshot] even on its
  unchanged path.
* Padding to 4,096 bytes moved the site from line 8 to 67. The model
  grew by 15 bytes with the same 447 occurrences. At 4,096 source bytes,
  two and four guarded assignments yielded 547 and 747 occurrences.
  Charge input conversion, the guarded addition, its conversion to
  `Small`, and [copy-back] separately.
  Account for eliminated checks, imports, clone and overload attempts,
  temporary terms and split intermediates. In one [retained example], two
  discarded candidates consumed eight identifier increments and left no
  goals. Check both cumulative requests and simultaneous live storage.
* For each increment over **every** incoming `X` in 0 through 9, the true
  arm has `0 ≤ X ≤ 8`, hence `1 ≤ X + 1 ≤ 9`. The false arm preserves
  the range. Each successive site inherits that range. Bind both inequalities
  to that site's original occurrence, rule and split goals, or justify each
  elimination. In the base case, `GP_Check:0:VC_RANGE_CHECK:main.adb:8:18`
  corresponds to one proof record and two valid CVC5 leaves. A [retry on one endpoint]
  cannot supply the other. The [fixed scheduling analysis] excludes
  counterexamples. Account for failed preparations, fallback,
  counterexample and RAC paths, solver outputs and
  session saves, or establish why each is unreachable. Successful attempts
  alone supply no bound. Preserve the [automatic completion premise] for
  all required checks under the actual step and memory limits.

## From proof to executable eligibility (#212)

The [project-wide invocation][current driver] needs `main~1.spark` plus
[all four common reports] even with no IO call. The [runtime ledger] gives
36 proof and 12 flow rows for IO, 11 and 7 for Arguments, and none for
the two imported interfaces. The IO and Arguments retained bounds of
151,552 and 95,232 bytes depend on those sources and producer schemas.
Recheck any change to either.

The [reporter] parses full trees for summary and SARIF. Take the maximum
for sequential per-file parse storage and accumulate retained symbols and
results over the project. Bound warnings, span rendering, headers, fixes,
times and [summary arithmetic], including `100 * Part` before conversion.
Per-file exceptions can leave partial results and allow collection to
continue. Exit status alone cannot establish coverage.

Silver's [reader] rejects read and close errors, truncation of a JSON
value and retained-buffer overflow. For each genuine report
subtract the byte lengths of the [selected check_tree values] from raw
length and add two bytes per replacement. Keep all other whitespace.
Check raw and projected depth ≤64 and [current capacities] of 268,435,456
bytes for Main and 262,144 for each library. The [audit] checks every
emitted record. It relies on complete generation and accurate reporting.
A missing-leaf control must inspect the original evidence before projection.
Retain the [initial identity checks] and [post-proof and post-build checks]
for the original and library bytes. Any changed original needs its own
evidence. These downstream calculations leave the earlier discovery
obligations open.

## Replay the base counts

Run from the repository root with `base` set to the base run's Silver
program directory. The following checks the model counts and both
[installed runtime manifests][both digests] without invoking the tools.

```sh
python3 -B - "$base" <<'PY'
import hashlib, json, sys
from pathlib import Path
base = Path(sys.argv[1]).resolve()
alire = base.parents[2] / ".tools/linux-x86_64/alire"
sha = lambda b: hashlib.sha256(b).hexdigest()
spark = alire / "cache/releases/gnatprove_16.1.0_82528bef/libexec/spark"
assert sha((spark/"bin/gnatwhy3").read_bytes()) == "7c8c302f65a98e66159f6514045f4c2634aab5c556eea0a7d6fd1f39dc35a368"
for root in (spark, alire/"toolchains/gnat_native_16.1.0_9f74f58a"):
    src = root/"lib/gcc/x86_64-pc-linux-gnu/16.1.0/adainclude"
    rows = []
    for f in sorted(src.rglob("*")):
        if f.is_file():
            b = f.read_bytes()
            blob = b"blob " + str(len(b)).encode() + b"\0" + b
            rows.append(dict(path=f.relative_to(src).as_posix(), bytes=len(b),
                             sha256=sha(b), git_blob_sha1=hashlib.sha1(blob).hexdigest()))
    assert sha(json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()) == "76a5413f5083da098347755f795a1d1d84804c9984ffc97da8199b0c3e77014c"
data = (base/"obj/gnatprove/main__update.gnat-json").read_bytes()
assert len(data) == 17280 and data.endswith(b"\n")
def walk(x):
    yield x
    if isinstance(x, dict):
        for key, value in x.items():
            yield key
            yield from walk(value)
    if isinstance(x, list):
        for value in x:
            yield from walk(value)
items = list(walk(json.loads(data)))
tags = [x[0] for x in items if isinstance(x, list) and x
        and isinstance(x[0], str) and x[0].startswith("W_")]
assert len(tags) == 447
assert not {"W_VARIANT", "W_UNIVERSAL_QUANTIF", "W_EXISTENTIAL_QUANTIF"}.intersection(tags)
assert len(items) == 2992
assert sum(len(x) for x in items if isinstance(x, (list, dict))) == 2990
assert sum(len(x.encode()) for x in items if isinstance(x, str)) == 6683
PY
```

[R92]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-providers-auxiliaries-round92-20261024/README.md#L32-L53
[October grammar]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/language.md#L166-L175
[excluded named subtypes]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/language.md#L208-L216
[current driver]: ../../../../src/silver.adb#L241-L289
[retained startup]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-main-entry-capacity.md#L22-L52
[541-byte project]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-fixed-report-composition-20261024/gpr-baseline/inputs/program.gpr
[six library source hashes]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-fixed-report-composition-20261024/paths/source-manifest.json#L114-L128
[vendor gnatwhy3]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-main-construction-demand-20261024/prefix-consumers/binary-version-path.json#L2-L13
[sorted manifest]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-fixed-report-composition-20261024/paths/check.py#L57-L75
[both digests]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/unbounded-programs/retained-source-closure-20261017/source-inventory.json#L981-L996
[conditional 188-byte path bound]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-fixed-report-composition.md#L202-L236
[producer]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-producer-capacity.md#L62-L119
[fold]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-main-construction-demand-20261024/prefix-auxiliary/auxiliary.py#L48-L123
[adapter snapshot]: ../../../../src/silver_image_adapter.adb#L192-L210
[copy-back]: ../../../scalar-procedures-report-capacity.md#L87-L115
[retained example]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-main-why-storage.md#L282-L313
[retry on one endpoint]: ../../segmented-positions-20261220/endpoint/README.md#L18-L45
[fixed scheduling analysis]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-producer-driver-envelope.md#L21-L63
[automatic completion premise]: ../../../trusted-boundary.md#L34-L43
[all four common reports]: ../../../../src/silver_libraries.adb#L51-L99
[runtime ledger]: ../../../report-capacity.md#L166-L204
[reporter]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-required-report-consumers.md#L120-L167
[summary arithmetic]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-required-report-consumers.md#L211-L242
[reader]: ../../../../src/silver_report_reader.adb#L30-L78
[selected check_tree values]: ../../../report-capacity.md#L10-L41
[current capacities]: ../../../../src/silver_library_reports.ads#L17-L24
[audit]: ../../../../src/silver_library_reports.adb#L7740-L7826
[initial identity checks]: ../../../../src/silver.adb#L616-L655
[post-proof and post-build checks]: ../../../../src/silver.adb#L690-L756
[12 workers and counterexamples off]: https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-parallel-logging-prefix.md#L11-L23
