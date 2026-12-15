# Indexed package artifact names on Linux

The shipped PR #482 compiler admits a three-unit program whose proof fails
during Global contract generation. GPRbuild reports `ERRNO = 36 (File name
too long)` and Silver exits 3. The input filenames are valid on this host.
This was observed while checking the inherited package route for #508.

## Reproduce the author inputs

From the repository root, generate the three files from the
[package counter](../../../samples/package_counter) at `ffffe92a54`.

```sh
ulimit -S -s 65536
silver_name_case=$(mktemp -d)
python3 - "$silver_name_case" <<'PYTHON'
from pathlib import Path
import subprocess
import sys

directory = Path(sys.argv[1])
name = b"P" + b"a" * 247
stem = name.decode("ascii").lower()
for original, sibling in (
    ("counter.ads", stem + ".ads"),
    ("counter.adb", stem + ".adb"),
    ("main.adb", "main.adb"),
):
    source = subprocess.check_output(
        ["git", "show", f"ffffe92a54:samples/package_counter/{original}"]
    )
    (directory / sibling).write_bytes(source.replace(b"Counter", name))
PYTHON
silver_executable=$(python3 scripts/dev.py paths --field executable)
"$silver_executable" check "$silver_name_case/main.adb"
"$silver_executable" compile "$silver_name_case/main.adb"
```

The spec, body and Main contain 658, 829 and 1,479 bytes, totaling 2,966.
Each author package filename occupies 252 bytes. The baseline also expects
a `~1.spark` report whose name would occupy 256 bytes, exceeding this host's
255-byte component limit. The recorded failure occurs earlier in GPRbuild.
Use the installed executable built from the baseline or from the candidate
for the corresponding run.

The [receipt](receipt.json) identifies the source, binary, and the two managed
runs. [Admission log](check.log) · [Compilation log](compile.log)

## Short physical names on the same inputs

With the same 2,966 bytes and indexed GPR unit names, proof succeeded with
`pkg_unit.ads` and `pkg_unit.adb` as the physical package snapshots.
The package's entities retain the full 248-character Ada owner. Their source
locations use those physical filenames. The `pkg_unit~1.spark` report has a
16-byte filename and the coverage summary uses `pkg_unit~1`. The independent
auditor counted 20 flow and 48 proof checks in six reports. Native build `20261211T043242-4ee8efe9f039` bound and linked
the program. Execution `20261211T043355-c173dd9fd7f8` printed ` 9` followed
by a newline. This producer control used a hand-built GPR. The delivery
regression exercises the compiler-generated workspace and both auditors.

At candidate `542e01875f`, managed build `20261211T043740-c53f6eb8b6aa`
produced the repaired compiler on Linux x86-64. Managed regression
`20261211T043920-f2ae29e4c0aa` passed all four selected tests. It included
the 248-character reproducer, a package logically named `Pkg_Unit`, the
ordinary counter, both report auditors and report-mutation controls. The
three-unit compile tests compared each snapshot to the original source,
verified the package's GPR naming clauses, counted six reports and checked
the linked program's exact output. An earlier test launcher supplied case
names as positional arguments to discovery and exited before executing a
test (`20261211T043838-5765de98c471`).

At `14c5b2dbe7`, the updated regression checks the genuine artifact sets for
both the 248-byte package and a package logically named `Pkg_Unit`. Each
case changes one SARIF field at a time on a required range proof. It
substitutes an incorrect logical owner or changes `pkg_unit.adb` to
`other/pkg_unit.adb`, retaining the same basename. The independent auditor
requires the exact physical URI and full Ada owner for applicable Main and
package proof, termination and `out` initialization witnesses. The
`Pkg_Unit` case tests a different operation of that package as the wrong owner.
Linux x86-64 run `20261213T013105-89cd77c5cd27` reproduced all four missing
rejections with the earlier auditor. The repaired run
`20261213T013232-3a09a7872581` at `14c5b2dbe7` passed all 180 selected tests,
including these controls.
[Regression](../../../tests/test_library_packages.py) · [Evidence auditor](../../../scripts/check_evidence.py)

```sh
ulimit -S -s 65536
python3 scripts/dev.py test --jobs 1 -- -p test_library_packages.py \
  -k test_long_logical_name_and_package_named_like_the_workspace_alias
```

## Physical package components

The driver opens the full lowercase author siblings first. In the private
workspace the physical stem is the lowercase package name through 64 ASCII
bytes, inclusive, or `pkg_unit` for longer names. The project associates the
full lowercase unit name with the selected spec and body at index one. Both
snapshots retain the author bytes, and the driver compares them on capture
and after proof and build. The reports use full logical owners and the
physical snapshot filenames at the original source coordinates.
[Driver](../../../src/silver.adb) · [Report metadata](../../../src/silver_application_report_metadata.ads)

Let `s` be the length in bytes of the physical stem `stem`. The retained
ordinary 248-byte case and the protected probe with a 75-byte package and a
72-byte singleton used `s = 8`. These component bounds also cover stems
through 64 bytes.

| Stage | Filename or identifier | Maximum bytes |
| --- | --- | ---: |
| Private source snapshots | `stem.ads`, `stem.adb` | 68 |
| Data representation | `stem.ads.json`, `stem.adb.json` | 73 |
| Proof or build stream capture | `stem.ads.stdout`, `stem.adb.stderr` and the other source/stream combinations | 75 |
| Compiler switch file | `stem.cswi` | 69 |
| Indexed object | `stem~1.o` | 68 |
| Data representation, phase one, final proof or native ALI | `stem~1.ali` | 70 |
| Indexed SPARK report | `stem~1.spark` | 72 |
| Coverage summary identifier | `stem~1` | 66 |
| Indexed flow trace | `stem~1__flow__2147483647.trace` | 90 |
| Per-entity Why model | Producer basename including `.gnat-json` | 64 |
| Per-entity Why session directory | Same basename without `.gnat-json` | 54 |

The flow trace allows the full pinned Natural width. The Why name has its own
producer limit, with a digest prefix and retained tail for long names. Both
retained cases include a 64-byte Why model name. The naming scheme's collision
behavior is a producer premise. The session's `why3session.xml` and
`why3shapes` children have fixed names.
[Flow trace allowance](../../bounded-library-packages-report-capacity.md#new-multiplicity-implicit-state-outputs)
· [Why filename constructors](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L226-L357)
· [Why filename suffix](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/why/gnat2why-driver.adb#L600-L604)

The selected Main and runtime filenames, Image adapter files, `program.gpr`,
`ravenscar.adc` on the protected route, proof directories, `gnatprove.out`,
`gnatprove.sarif`, `main~1.bexch`, `b__main~1.{ads,adb,ali,o}` and `bin/main`
are independent of the package name. A fresh private workspace and
explicit source selection isolate each package, including a genuine
`Pkg_Unit`, from other invocations and neighboring author files. The
existing name exclusions protect compiler-owned units. The binder's double
underscore and the index marker are outside the admitted identifier forms.

The caller's original sibling basenames must fit the host. A 255-byte
component limit allows an author stem of up to 251 bytes with the required
four-byte extension. This is a filesystem constraint. The selected roots
must also leave usable full paths within Silver's and the host's limits.
The project must stay stable through proof and build. The ledger relies on
the pinned producer's naming and authentic output. Temporary tool and
solver files depend on that toolchain and the available workspace.
[Trusted boundary](../../trusted-boundary.md#source-identity-and-program-proof-evidence)
