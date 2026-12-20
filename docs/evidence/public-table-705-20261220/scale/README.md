# Can the full reader carry a later defining position?

**[Research #708](https://github.com/berkeleynerd/silver/issues/708) under #89.** Use a private copy of the [#705 harness](../native/build.sh)
with a 4,265-byte input guard for this test only. Keep the original
implementation as a control. This isolates one procedure and one formal
as their offsets grow. It tests traversal and table export on the full
original under runtime checks. The changed contracts would need new
proofs before reuse. [Production](../../../research/source-cap.md#limits-that-must-be-separated)
remains at 4,096 bytes.

## Why separate the bounds?

[Read_Form](../../../../src/silver_output_profile.adb#L9697-L9722)
checks its [own ceiling](../../../../src/silver_output_profile.ads#L16-L23)
before rebasing, work counting and token traversal. The [lexical cursor](../../../../src/silver_output_lexical.ads#L6-L8)
uses [Silver_Profile](../../../../src/silver_profile.ads#L4).
[Position zero](../../../../src/silver_output_lexical.ads#L73) denotes failure.
Success needs room for the exclusive end at length plus one.

Keep both existing constants at 4,096. Introduce a separate bound for
text, cursors and the relevant contracts, including [Normalized](../../../../src/silver_output_profile.adb#L155-L164),
[Form_Result](../../../../src/silver_output_profile.adb#L9649-L9656),
the [scalar](../../../../src/silver_scalar_literals.ads#L5-L7) and
[capacity literal](../../../../src/silver_integer_literals.ads#L5-L6)
positions and [metadata validation](../../../../src/silver_procedure_bindings.ads#L62-L82).
Audit the adapter's [own assertion](../native/read_table.adb#L17-L29).
The harness compiled 17 Silver units. Their 31 source files match
the repository byte for byte. They contain 308 occurrences of
`Text'Length in 1 .. Max_Source_Length` and 17 with `Packages.` qualification.
That inventory includes other paths. Review changed contracts individually.
Freeze [payload capacity](../../../../src/silver_output_lexical.ads#L276),
[operator count](../../../../src/silver_output_profile.ads#L17-L20),
[aggregate cells](../../../../src/silver_array_bindings.ads#L11-L27)
and all table extents. Restrict this probe to known fixtures. Arbitrary
input can exhaust [group counters](../../../../src/silver_scalar_expressions.ads#L225-L230)
without spending operators.

[Parser_State](../../../../src/silver_output_profile.adb#L288-L308)
embeds entire tables. [Procedure metadata](../../../../src/silver_procedure_bindings.ads#L13-L52)
allocates 141 signatures and 585 formals even here. Scaling the shared
constant to 4,265 would silently change those counts to 147 and 609.
[Dispatch](../../../../src/silver_output_profile.adb#L4272-L4291)
constructs eight candidate states before selecting one. The [procedure body](../../../../src/silver_output_profile.adb#L9498-L9518)
also holds locals, bound inputs and the starting frames.

In the existing Linux x86-64 `read_table` from run
`20261220T134704-6b18bc25006d`, GNU objdump 2.44 shows fixed stack
subtractions of 1,290,768 and 1,458,760 bytes in the generated
`Declaration_At` and `Procedure_Body_At` wrappers respectively.
Both use 129,072-byte copies. `Normalized` also adjusts the stack
dynamically and calls the secondary stack allocator. Inspect with
`objdump -d --no-show-raw-insn`, looking for
`silver_output_profile__` and `___wrapped_statements`.
These observations cannot bound peak stack use.

## Small discriminating cases

For [source(1, n)](../../main-capacity-689-20261220/family.py#L20-L30)
the first bytes are `n − 167` for Update and `n − 159` for X.
Check each threshold and the preceding size.

| Bytes | Field that first exceeds 4,097 here |
| ---: | --- |
| 4,097 | EOF cursor |
| 4,256 | X exclusive end |
| 4,257 | X start |
| 4,259 | Update exclusive end |
| 4,265 | Update start |

Retain assertions and overflow checks. Log both form outcomes, header,
installation and final positions. Compare original name bytes, bounds,
mode, slice and effects across all four renamings. Move padding after
the names to hold offsets fixed. Try decoys, a bad closing name, a bad
footer after installation and 4,266 bytes. Require empty public metadata
when both forms fail. For a separate storage control, set only one
table maximum to one at a time. Add a second distinct procedure with
one formal. Require the [corresponding guard](../../../../src/silver_output_profile.adb#L9568-L9572)
to fire and no partial export. Check the two-entry positive control
before reducing either maximum.

Capture record sizes, `-fstack-usage` output, primary and secondary
stack peaks and RSS under the same [65,536 KiB limit](../native/test.sh#L6-L11).
Stop at the first failed check or unexpected capacity change.

[Raw](../../../../src/silver_library_reports.adb#L4078-L4084)
and [projected](../../../../src/silver_library_reports.adb#L1595-L1609)
name lookup still reject larger originals. [Formal spelling](../../../../src/silver_library_reports.adb#L2037-L2045),
[coordinate width](../../../../src/silver_library_reports.adb#L1333-L1345)
and [site lookup](../../../../src/silver_application_report_metadata.adb#L5-L18)
are separate dependencies. Follow the [continuing authority](../../../session-memory.md#2026-12-20--follow-defining-positions-through-the-compiler)
for isolated research. Keep production policy in force. Return to the
owner for changes to the Oracle, trust assumptions or production policy.
