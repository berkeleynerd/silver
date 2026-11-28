# Actual_Name_Step and qualified procedure actuals

The original source check found a 46-token block in Ada between selector handling
and the ordinary name comparison. It declares a local reference, reads it at
the first nontrivia cursor, and returns its endpoint with Free set to True when
the qualifier is present and the full reference fits in the scanned span.
For `p.x` with target `p`, the full span 1..4 advances to 4. With the limit
set to 2, the member lies outside the span and the comparison at `p` detects
the alias. The complete 101,032-token implementation matches its reviewed pin.
The ordinary function body, including the named end, has 404 tokens.
[Token comparison](native-tokens.json)

The typed guard evaluates its initializer in the outer frame, evaluates the
test and early return in the inner frame, and resumes the false path in the
outer frame. The checked command rejects reading the local reference on that
outer path. The existing source-bound Read_Reference equation supplies its
value over the full native cursor domain. The Step and recursive Free contracts
cover zero, rejection and truncated inputs. The public pairwise nonaliasing and package effect theorems still hold
over their original domains.

Several former intermediate theorems treated any identified package prefix as
a bare name. The updated identifier step describes both bounded qualification
and fallback. A bare grammar production supplies a no-single-dot fact. A
delimiter or following expression supplies the corresponding fact for its
predecessor. A partial reading that ends on the package word yields an exact
scan trace at its endpoint when that endpoint equals the scan limit or cannot
begin qualification. The procedure and package alias checks use the actual
payload endpoint to obtain this fact. Qualified scalar and Boolean reads use
the qualifier in binding identity. The qualified validity query traverses its
entire source spelling for every writable target.

## Focused Linux evidence

| Checked scope | Managed run | Audited modules | Fresh declarations |
| --- | --- | ---: | ---: |
| Final Step model, scoped command, inherited calls and recursive Free interpretation | 20261128T080719-eb2f5123f6a8 | 118 | 16,497 |
| Grammar readings, payloads and pairwise procedure actuals | 20261128T075000-6896eb3741ad | 155 | 13,098 |
| Final package argument aliases, source effects and call-finish interpretation | 20261128T080818-d866dcdc755e | 658 | 79,741 |
| Exact Step source equality and the checked Output source binding | 20261128T080903-db2be51e8e1c | 157 | 98,788 |

These managed checks used Lean 4.34.1 on Linux x86-64 with eight automatically
allocated Lake workers, eight threads per process, and 8192 MiB per process.
Each check retained its incremental build and fresh imported-declaration audit.
The evidence records kernel replay as unrequested. The complete Bundle
checkpoint remains open under #416.
[Run records](runs.json)

Each successful run rechecked all 1,767 captured source inputs and both tools
before subsequent changes. The final grammar audit's inputs differ from the
final tree only in ProcedureNameNative, outside its 155-module closure. Final
closure, workspace, owned-object and native-source hashes are retained.
[Final comparison](final-recheck.json)

The first workspace-wide cache transfer was discarded by the managed runner
because the new workspace lacked its tool marker. Later local checks reused
their own matching objects. Before the exact-source check a separately verified
transfer supplied the output binding. All 48 module sources matched across the
two managed workspaces, including 17 generated certificates. The transfer
compared all 141 native files, generation and configuration inputs, both tools
and all 768 files in the selected artifact families. The final run built Step
anew under normal Lake rehash and freshly audited the imported Output source
binding. [Initial cache record](cache-seed.json) ·
[Output binding transfer](output-binding-cache.json)

The original broad check 20261128T053127-9c8c703174a1 recorded the false source
equality. During repair a logically matching first renderer used String.splitOn
to emit the qualified type. The exact source decision could not reduce that
operation in the kernel. The final typed command stores both identifiers in the
source tree, compares their joined spelling in its type checker, and renders the
three tokens directly. The final core and package-caller runs supersede the
corresponding checks of the initial renderer.
[Iteration record](checkpoint.md) · [Review inputs](review-inputs.json)

Independent review cleared the complete frozen proof diff and checked the
source of each grammar-boundary fact against the final public domains.
[Review disposition](review.md)
