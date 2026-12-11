# Indexed package artifact names on Linux

The shipped PR #482 compiler admits a three-unit program whose proof fails
during Global contract generation. GPRbuild reports `ERRNO = 36 (File name
too long)` and Silver exits 3. The input filenames are valid on this host.
This was observed while checking the inherited package route for #508.

To build the inputs, take [the package counter](../../../samples/package_counter)
at `ffffe92a54`. Replace each occurrence of the Ada identifier `Counter`
with upper-case `P` followed by 247 lower-case `a` characters. Use the
lower-case package name for the two sibling source files. Keep `main.adb`.
The three units total 2,966 bytes. Each package source filename occupies
252 bytes. The driver also expects a package report with a `~1.spark` suffix,
which would require a 256-byte component on a filesystem allowing 255.
The recorded failure occurs earlier in GPRbuild.

The [receipt](receipt.json) identifies the source, binary, and the two managed
runs. [Admission log](check.log) · [Compilation log](compile.log)

## Short physical names on the same inputs

With the same 2,966 bytes and indexed GPR unit names, proof succeeded with
`pkg_unit.ads` and `pkg_unit.adb` as the physical package snapshots.
The package's entities retain the full 248-character Ada owner; their source
locations use those physical filenames. The report and coverage summary use
`pkg_unit~1`. The independent auditor counted 20 flow and 48 proof checks
in six reports. Native build `20261211T043242-4ee8efe9f039` bound and linked
the program; execution `20261211T043355-c173dd9fd7f8` printed ` 9` followed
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
