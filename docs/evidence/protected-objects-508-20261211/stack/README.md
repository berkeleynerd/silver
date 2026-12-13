# Linux stack measurements for protected objects

On December 13, 2026, the Linux x86_64 compiler at the native inputs of
`a7e97e1731` handled all nine 4,096-byte admission probes at 64 MiB.
The [measurement record](measurements.json) retains the exact ASCII sources,
their SHA256 values, both compiler digests, the expected exit status and the
observed status at each stack size. Exit 0 means acceptance and exit 2 means
normal rejection. A stack overflow gave exit 1. The measurements describe
these inputs and builds. Sufficient stack remains an environmental premise.

## Admission

Each probe ran `silver check` on its own `main.adb` with the indicated soft
stack limit. The table shows the lowest successful point in a binary search
on a 64 KiB grid. The process environment and alignment can affect that point.
The two malformed statement cases omit the closing statements while staying
within the source budget. The grouped private initializer must also reject
because a private Boolean component requires a bare literal.

| Input | Levels | Expected | Before (KiB) | After (KiB) |
| --- | ---: | --- | ---: | ---: |
| Protected action, nested conditionals | 211 | Accept | 18,560 | 18,560 |
| Protected action, unclosed conditionals | 360 | Reject | 29,504 | 29,504 |
| Package wrapper, counted loops | 128 | Accept | 12,480 | 12,480 |
| Package wrapper, unclosed loops | 189 | Reject | 17,408 | 17,408 |
| Exported Boolean constant | 1,899 | Accept | 379,328 | 8,512 |
| Grouped private Boolean initializer | 1,910 | Reject | 382,400 | 9,472 |
| Ordinary Main, nested conditionals | 234 | Accept | 4,224 | 4,224 |
| Ordinary Main, unclosed conditionals | 399 | Reject | 4,224 | 4,224 |
| Local procedure, counted loops | 141 | Accept | 16,000 | 16,000 |

The original probes used managed runs `20261213T004139-2bd1a43db4fd` for
the action and wrapper and `20261213T004545-66a349b476ed` for the other five.
The first attempt at ordinary Main omitted the Silver_IO context clause
and stopped early. The table uses the corrected second series. Run
`20261213T005831-f9ca365cfe00` repeated all nine using an identical copy
of the compiler from managed build `20261213T005230-84ba337015e3`.
Each measurement used one worker on guest CPU 3. The source and compiler
digests were checked again when assembling the record.

## Cause and repair

The [independent diagnosis](diagnosis.md) found that the recursive static
Boolean primary reserved space for a parser result and body context on every
group, even though only the atom lookup needs those temporaries. The
[reader](../../../../src/silver_output_profile.adb) now calls a non-inlined
helper at that lookup. The rebuilt object has SHA256
`da986d6e5c219a7778cbc3ea85ca1ea5ba7f78599fd98fb5999246ece2be194c`.
Its wrapped primary reserves 80 bytes at offset `0x5fddf` and calls the
helper at `0x5ffed`. The large reservation moved to the helper at
`0x5f9ad`. These are individual instructions in this object, not total frame
sizes. The helper retains the original context, precondition and lookup.
[Lean interpretation](../../../../proof/Silver/StaticBooleanNative.lean) ·
[Physical checks](../../../../proof/Silver/StaticBooleanActualSource.lean)

## Compilation and execution

The earlier 16 MiB run `20261213T003954-ff34a5a3830f` failed in action
admission. With the shell at 64 MiB, `20261213T004215-316e623c3e10` passed
the action and wrapper. The older named-array test still set its own limit
to 16 MiB and failed during the compiler's second read of the counted
procedure after successful admission. Both runs remain failures.

On the repaired build, `20261213T005314-3c9054f16397` passed 38 methods
in 124.953 seconds of test time on CPU 6. The Linux shell used
`ulimit -S -s 65536`. The [protected tests](../../../../tests/test_protected_objects.py)
exercise the full native route for the valid action, wrapper and grouped
export, the 4,097-byte rejections, malformed in-budget cases and mixed line
endings. The [named-array test](../../../../tests/test_array_parameters.py)
keeps 16 MiB admission for the counted procedure and uses 64 MiB for its
full route. The other five shapes retain their 16 MiB full-route checks.
The tests restore their original soft limits. The focused controls also
exercise both report readers. Run the selected checks with the built compiler
from the checkout root.

```sh
ulimit -S -s 65536
python3 scripts/dev.py test --task 511-stack -- \
  -k source_limit_loop_shapes -k deep_action -k deep_boolean_export \
  -k mixed_line_endings -k test_protected_reports
```

Later additions to the report tests can change the method count. This
checkpoint supplies no macOS or Linux ARM64 measurement and leaves the
broader capacity work in #119 unchanged.
