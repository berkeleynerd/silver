# Inserting one formal into the private procedure table

[Issue #719](https://github.com/berkeleynerd/silver/issues/719) · Linux x86-64 · 2026-12-20

The [original parameter step](../../../src/silver_output_profile.adb#L8994-L9034)
differs from the refined [#708](../native-positions-708-20261220/README.md)
step only in its text precondition. The earlier guard on literal length
moves these lines down by one in the private copy. All 31 reader files
match #708's proof inputs. The two parameter pools and the value bounds
stay fixed. This run excludes the [separate changes for opening counts](https://github.com/berkeleynerd/silver/issues/715).

## Native result

Managed run `20261220T153212-85524983bc73` checked the full subprogram
at private line 9008. Both flow checks and all 20 proof checks passed, including
15 preconditions, four range checks and the postcondition. The report
contains 118 proof branches. The single Why3 session has 120 valid
leaves. The replay reconciles SARIF, totals and the 131 recursive
contract and numeric variant warnings. No obligation was suppressed.

This check requires the resulting state to be valid even on failure.
A nonzero result must advance the cursor and increase the formal count
by one. It preserves the count of procedures, the function table, the
first formal index and purity. The native contract alone does not
specify the spelling or mode of the entry, or which terminator led to
the result.

The [comparison](native.py) matches all 22 sites to the retained
[production run](../line-input-667-20261219/native.json) after correcting
for the intervening line. The postcondition and runtime safety claims
each have the same 22 direct dependencies in both reports.

* Both use the postconditions of `Skip_At`, `Name_After`, `Take_Token`
  and `Formal_Type_At`.
* Both use the effect and runtime safety claims of those four functions
  and of `Valid_State`, `New_Name_Allowed`, `Equal_Name`, `Hide_Name` and
  `Append_Formal`.

This checks the caller under its imports. It does not reprove all
nine private helpers, equate the formulas at matching sites, establish
the complete reader's correspondence or permit admitting longer files.

## Replay

From this checkout, use Python with assertions enabled.

```bash
p="$PWD/docs/evidence/parameter-719-20261220"
python3 -B "$p/native.py"
```

The [archive](native.json.xz) holds the private reports, command,
declared input hashes, tool digests and extracted production sites and
assumptions. Offline replay regenerates the private inputs and uses the
[#708 checks](../native-positions-708-20261220/audit.py). On the original
host the collector also checks the production report hash against the
published #667 record, all declared input hashes, the terminal journal
and the actual private files. With the original lab and managed run
directory available, repackage and compare them.

```bash
python3 -B "$p/native.py" "$lab" "$runs" "$lab/copy.xz"
cmp "$lab/copy.xz" "$p/native.json.xz"
```

For a new experiment set R to a matching configured Linux checkout.
Check the managed run summary and available CPUs. Use a new lab.

```bash
export R
lab=$(mktemp -d)
bash "$p/native.sh" "$lab/native" >"$lab/native.log" 2>&1
```

[The check](native.sh) used CPUs 4–7, four workers, a 64 MiB stack,
4,000 MiB per prover and a 60-second timeout. It took 131.04 seconds
including 107.22 in the tool phase. This is an experimental subprogram
check using a private project, outside the production assurance record.
