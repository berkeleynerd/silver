# Source-cap inventory for #623

The target is the original source at `23c14e91a90bd862233b40f2caa43c572b5be7b4`.
The [Linux #661 audit](https://github.com/berkeleynerd/silver/tree/23c14e91a90bd862233b40f2caa43c572b5be7b4/docs/evidence/line-input-667-20261219)
covers the implementation at `ac4519e3a9b4ce0ff5cd8ac0e5de5dfe692d4ba5`.
[Reconciliation](reconciliation.json) checked hashes against those retained
receipts, including every input and tool, all 3,188 workspace files (including
the generated certificates), all 19,108 Lean build artifacts and 91 native
reports. It also checked each unit's flow and proof counts against its
archived `.spark` report. The original complete runs used cached Lean
outputs with a fresh axiom audit and existing native sessions and cache.
This inventory performed no fresh full proof or kernel replay.

## What the source says

[Named declarations](lean.tsv) provide the primary file, line, fully
qualified name and matching lines. Of 19,820 named theorems, 473 in 257 files
mention the symbol (455) or a numeric candidate alone (18). A statement or
premise contains a match in 333. The other 140 have matches only in their
proof. Of 68,104 indexed non-theorems, 251 use the symbol, 40 have only a
numeric match and one defines the constant. These are review candidates.
Only a checked change can show whether a given proof needs rewriting.

The local input modules contribute 17 direct theorems, all symbolic. Removing
those leaves 438 symbolic and 18 numeric matches. The planning estimate
reported 438 and 17 respectively. The earlier list of declarations was
unavailable, so no specific earlier omission is inferred. This scan includes
both boundary examples in `ComposeExamples.lean` and the report line bound
in `ProtectedWhyNativeHeader.lean`. The `queue` column groups module names
for reading. It does not classify the semantic role of each use. For
example, a payload length proof can appear in a source scanner module.

The scanner uses [.ilean declaration positions](positions.tsv.xz) and
the actual source text. Those editor indexes are a navigation aid outside
the audited artifact list. It scans exact `maxSourceLength`, 4096 and 4097
tokens, including the 4_096 and 4_097 spellings. A top-level assignment
inside a statement's `let` is skipped when finding the proof. It checks
line-oriented theorem headers and independently lists all remaining symbol
sites. [Four shared parameters and two anonymous examples](outside.tsv)
fall outside named declarations. The scanner filters strings, comments and
generated candidates in this corpus. It is a lexical heuristic. Different
numerals, arithmetic encodings, aliases and future syntax can escape it.

[Embedded text](embedded.tsv) separately lists declarations containing
native spellings, string, comment or generated certificate candidates.
[Import distances](imports.tsv) conservatively propagate source hits to
3,071 of 3,186 Lean modules, including modules that only import a consumer.
Distances are zero at roots and a dash marks no observed path.

## Native and original-source correspondence

[Native sites](native-sites.tsv) and [whole-unit totals](native-units.tsv)
give 421 occurrences of `Max_Source_Length` in 30 files and 20 units.
Those units have 8,515 proof checks and 1,545 flow checks. The earlier
8,321 counted proof checks alone. The new input profile adds 189 and the
driver adds five. Flow rose by 68. Counts include all checks in affected
units. Groups overlap and are not attributable to individual sites.

* `src/silver_profile.ads:4` and `src/silver_output_profile.ads:16` each
  define 4,096. `silver_application_units.ads:8` and
  `silver_package_bindings.ads:14` refer to the profile. The driver has
  limits at lines 67, 84, 136, 290 and 775. Shared storage, cursor
  subtypes and table factors survive a change to the admission predicate.
* `silver_libraries.ads:7` names a separate 16,384-byte library buffer.
  Excluding that namesake leaves 19 units. [Reverse with-clause
  reachability](native-with.tsv) from them identifies 24 units, including
  the library unit indirectly via reports. This scans simple explicit
  context clauses in tracked files, excluding implicit and generated
  dependencies. `silver_library_reports.adb` alone contains 14 literal
  uses covering source and call-name checks. The same numeral appears
  independently in `silver_io.ads`, path facts, exponent and platform
  limits. No payload expansion follows from these matches.
* [Source bindings](bindings.tsv) map 28 of the 30 symbol-bearing files
  to named Lean `include_str` declarations. The catalogue and separate
  library specification have no such direct hit. A dash records just
  that search result. For example, inspect `ProfileSpecSource.lean`,
  `ProfileSpecCertificate.lean` and `ReviewedSourceShape.lean` alongside
  `Admission.lean`. In `ApplicationUnitsSourceBridge.lean:14–45`, the
  checked native interpretation and exact original units still depend
  on fitting, validity and padding. A changed layout needs new evidence
  for the authoritative bytes, spans, history and implementation.
  `GuardedObligations.lean:31–83` separates a general discharge test
  from its fixed uniform schema. `Current.lean:241–267` still assumes
  pinned tool completion. Neither a reference graph nor an example
  establishes automatic proof for an enlarged language.

## Elaborated dependencies

The [reader](Dependencies.lean) traverses all 308,678 imported
Silver constants, including private and generated declarations from the
cached `Silver.Audit` environment. It records references from types and
from stored values (including proof terms and opaque bodies), plus Lean's
structural dependencies for inductives and recursors. The [environment
record](environment.json) identifies 2,539,950 distinct ordered
reference pairs and compares the editor index with the imported names,
origin modules and theorem kinds. [Immediate references](elaborated.tsv)
list named source declarations. If both type and value mention the
constant, the type takes priority. Source uses inside tactics need not
survive elaboration. Conversely, an inferred implicit argument, section
parameter or generated proof can introduce additional references.

All 88,031 editor entries matched their imported module and name.
Among the 19,820 named theorems, the elaborated constant occurs
directly in 475 types and 1,072 further proof terms. Of these 1,547
theorems, 1,097 omit the literal symbol in source. For example,
`ProtectedCurrentInventory.lean:54` picks up the shared length premise,
and the proof term of `GuardedObligations.lean:79` depends directly on
the constant through the uniform schema. These counts overlap the text
scan. Neither set is a list of known failures.

[Reachability](reach.json) is measured separately for three overlapping
sets of roots. Each count includes its roots.

| From | Constants | Modules | Named theorems |
| --- | ---: | ---: | ---: |
| Only `Silver.maxSourceLength` | 35,769 | 2,334 | 12,046 |
| All 765 source candidates | 48,209 | 2,527 | 13,699 |
| 28 authoritative native source bindings | 1,170 | 127 | 185 |

The [compressed witness table](witnesses.tsv.xz) keeps one shortest path
per reachable declaration and root set. Each `via` field names the next
dependency toward a root, with `-` for the root itself and `.` for no
observed path. The graph measures stored Lean references, including
references needed only to state a type. It omits external declarations,
elaboration-time decisions and nonconstant dependencies such as byte
positions. It cannot say which consumers would still work after a change.

## Reproduction

Use Python 3.11 or later with the standard library. Set `TREE` to an
absolute path to the pinned checkout. From this evidence directory, run
`python3 -B replay.py "$TREE"`. It checks the two retained #661 evidence
digests, reruns the source scan and witness traversal in a temporary
directory, and compares the output byte for byte. This verifies internal
consistency given the retained navigation and dependency data. Regenerating
that data checks what was actually imported.

For a matching Linux installation, set `STAGE` to the audited Lean
installation root, `NATIVE` to the matching native root, `RUNS` to the
managed run archive and `WORK` to an empty absolute scratch directory.
Set `RUNNER` to the managed checkout for custom tools (it can be
`NATIVE`) and `CPU` to an available, reserved guest CPU. The actual extraction used
guest CPU 5 and one managed worker and Lean thread. Keep the existing
build read-only. The report check assumes the original installation paths
in the retained native tool manifest.

```sh
set -e
D="$PWD"
python3 -B verify.py "$TREE" "$RUNS" "$STAGE" "$NATIVE" > "$WORK/check.json"
cmp reconciliation.json "$WORK/check.json"
python3 -B index.py "$TREE" "$STAGE/.silver/linux-x86_64/proof/.lake/build/lib/lean" "$WORK/positions.tsv.xz"
cmp positions.tsv.xz "$WORK/positions.tsv.xz"
mkdir "$WORK/reader"
(
  cd "$RUNNER" || exit 1
  taskset -c "$CPU" python3 -B scripts/dev.py tool --task '#623' --jobs 1 \
    --workspace "$WORK/reader" --input "$D/Dependencies.lean" --input "$D/extract.py" \
    --input "$RUNS/20261220T034341-9dab65802cda/lean-evidence.json" \
    -- python3 -B "$D/extract.py" "$STAGE" "$WORK/reader"
)
python3 -B inventory.py "$TREE" "$WORK/result"
python3 -B graph.py "$TREE" "$WORK/result" "$WORK/reader/edges.tsv"
for entry in "$WORK/result/"*; do
  cmp "$entry" "$D/$(basename "$entry")" || exit 1
done
```

An early interpreted export was stopped after 123 seconds in
`20261220T092043-62252b6ceda7`. Its partial data was discarded.
The compiled reader in `20261220T092413-ff3fd132c1a7` stopped at its
550-second wall timer with 244,701 complete rows. The next run
`20261220T093351-76d9bd54f285` resumed the same traversal, repeated
1,024 rows and checked the overlap byte for byte before joining. A partial
final row was excluded. The delivered reader allows 1,600 seconds and
monitors its child for a 9 GB resident set. Optional continuation takes
an earlier edge file as the last argument to `extract.py` with a new
workspace and writes `joined.tsv`. Matching declaration cardinality,
unique names and all edge endpoints are checked during graph reduction.
The complete raw graph is omitted for size. Its digest and the compact
witnesses support comparison without an installation-specific archive.
