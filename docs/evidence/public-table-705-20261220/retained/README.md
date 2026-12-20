# Retained compiler evidence for the public procedure table

At `58c6bc3fd7` the #705 tree matched the production inputs from
`ac4519e3a9`. This is a fresh audit of retained Linux x86-64 runs.
No compiler proof or Lean build was repeated here.

## Repeat the checks

From the repository root, with Python 3.11 or newer, run

```sh
python3 -B docs/evidence/public-table-705-20261220/retained/audit.py
```

This offline check compares all 3,357 paths in `src`, `scripts`, `proof`,
`silver.gpr` and `alire.toml` (excluding Python bytecode caches) to the
[receipt](receipt.json). It checks both tracked #667 records and recomputes
the shared Lean input digest. The 3,188 workspace inputs include all 49
generated Lean candidates omitted from the 3,305 shared inputs. Each
summary hashes the sorted JSON map from relative paths to SHA-256 values
using Python's default JSON separators.

For the original host, add `--disk "$RUNS"` where `RUNS` is the registry
directory containing both run IDs below. The [auditor](audit.py) follows
the retained journals to their original `check` and `stage` worktrees and
requires the #667 `tmp/local-input-661/driver/focused-review.json` receipt.
It uses the repository's report policy and Lean candidate inventory.
Adding `--write` replaces the adjacent receipt after successful collection.
Only the disk check can revalidate archived files and current cache contents.

## What matched

* [Native](../../line-input-667-20261219/native.json) run
  `20261220T034646-4a3831f00d92` used GNATprove 16.1 with existing sessions
  and cache entries. All 2,776 inputs, 12 recorded executables and 91 reports
  matched. The [report audit](../../../../scripts/check_evidence.py#L3035-L3071)
  covered 89 units. In `silver_output_profile.spark` all 356 entities were
  in SPARK, with 846 flow and 5,933 proof checks. Each of 31,715 nonempty
  proof attempt groups contained a Valid result. The receipt lists 32
  selected entities by file (`s` for specification or `b` for body),
  declaration line, flow count, proof count and postcondition lines.
* The [Local_Procedures postcondition](../../../../src/silver_output_profile.ads#L73-L77)
  depends on the [Read_Form postcondition](../../../../src/silver_output_profile.adb#L9697-L9701).
  Z3 proved the former and Alt-Ergo proved the latter. The other two
  attempts in each group reported `High failure (signaled)`. The receipt
  lists direct `CLAIM_POST` dependencies. Other claims, such as effects
  and absence of runtime errors, remain in the original reports.
* [Lean](../../line-input-667-20261219/lean-complete.json) run
  `20261220T034341-9dab65802cda` used an incremental Lean 4.34.1 build
  and an axiom audit of 3,186 modules and 308,678 declarations, without
  a separate kernel replay. The disk check verifies the original log,
  source and workspace hashes, the workspace's sibling `src` link and the
  Lean and Lake binaries reached through the tool directory symlink.

## Cache boundary and cost

All 19,108 [recorded artifacts](../../../../scripts/check_lean.py#L249-L251)
matched, including `Silver.olean` at the import root. The snapshot also
covers the other 22,294 files in `.lake/build/lib/lean`, including 3,184
`.ir` files, and separately five shared libraries. These are observations
on 2026-12-20. The old run did not record their hashes. The check rejects
links inside the import tree and compares Lake trace output identifiers
to sidecar strings. It assumes a stable trusted toolchain and local cache.

On CPU 3 the offline check took 1.25 s and 36,368 KiB peak RSS. The full
disk replay took 16.24 s and 284,268 KiB, overlapping the offline checks.
In-memory changes to a source, certificate, script, project file and
tracked native record each caused the offline check to fail.
