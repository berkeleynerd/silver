# Scalar expression calls: retained-report capacity

2026-11-30, [#444](https://github.com/berkeleynerd/silver/issues/444) /
[#465](https://github.com/berkeleynerd/silver/issues/465).
The intended expression-call fragment fits the existing **268,435,456-byte
(256 MiB)** retained-report allocation. The sufficient bound is **258,868,079
bytes per package or Main report**, leaving **9,567,377 bytes**. The buffer
is reused between reports; this is not a bound on their combined size, original
proof trees, solver input, stack or peak process memory.

This account extends the historical
[scalar-procedure](scalar-procedures-report-capacity.md) and
[package](bounded-library-packages-report-capacity.md) ledgers for nested
Integer/Boolean calls, ordinary operators and the selected expression-function
bodies. Source remains limited to 4,096 bytes and 63 arithmetic/concatenation
operators. It changes no allocation, source limit, warning policy or Oracle
premise. The [capability's December 3 checkpoint](scalar-expression-calls.md#delivery-assurance-and-validation)
retains successful native and Lean/actual-source checks on its recorded inputs.
The [subsequent external-review response](reviews/review-c266f90cd0-gemini-response.md)
tracks the pending sequential-versus-common-pre-output procedure proof repair;
a repaired complete-assurance checkpoint remains pending.

The detailed [source account](evidence/scalar-expression-calls-444-20261130/capacity/source-account.md)
records the inspected definitions, pinned identities, reservation argument and
original analysis scope. Its [initial design](evidence/scalar-expression-calls-444-20261130/capacity/expression-call-capacity-design.md)
retains the earlier conditional calculations. The source argument uses the
existing pinned GNAT/SPARK assumptions, rather than treating examples as a
universal bound.

An [independent Astra Max review](reviews/review-scalar-expression-capacity-20261130.md)
found no material capacity defect and independently reproduced the counts.
The lead applied its two wording corrections about the internally attached
warning name and the frontend-generated return. Review links were normalized
when retaining the report; its conclusions are unchanged.

## Source and producer counts

Each distinct user caller/callee dependency is backed by a written call in that
caller. `Flow_Utility.Pick_Generated_Info_Internal` visits nested actuals;
the control-flow graph inserts their callees into `Direct_Calls`. Generated
globals serialize that set separately from proof dependencies and the transitive
call graph. `Generated_Calls` returns the direct set to
`Generate_Assumptions`; the latter deduplicates dependency tokens. A transitive
private-state effect therefore does not imply a transitive dependency edge in
the retained report.

Reserve two bytes starting at each callee identifier. Another callee cannot
start at the next byte: adjacent identifier letters form one token. The final
call in a complete unit still has a following separator. Thus nested, repeated
and bare zero-formal package calls all satisfy `E <= floor(4096/2) = 2048`.
This is an independent edge count, not an additional charge in the package
procedure hidden-write inequality.

Integer actuals can now contain calls with Boolean actuals and comparisons.
The earlier comparison-free explanation is insufficient. Charge all Integer
actual conversions independently: each actual owns its argument delimiter
and one byte of its leftmost value atom, outside that atom's nested payload.
This gives `floor(4096/2) * 2048 = 4,194,304` extra bytes. Some old conversions
are deliberately counted twice. The old joint bucket still covers roots,
components, comparisons, subscripts and result conversions, descending into
each typed call payload separately. Ordinary results reserve two bytes of
`return`; expression-function results reserve their body-introducing `is`.

The pinned frontend moves an expression body into one frontend-generated
simple-return body and synthesizes no Pre/Post pragma for these declarations.
The logical defining equality does not itself create a serialized Post claim,
a precondition check or an inline-check obligation. The existing two claim
headers and three dependency tokens per edge remain sufficient. Complete
body coverage and termination witnesses remain required, including unused
definitions. The source account traces the frontend, contract gates and
program/logical translation paths separately.

Reassociation warnings are charged to qualifying unparenthesized operator-child
edges, including either child. An operator occurrence has at most one parent,
so the shared operator limit bounds this count by 63. The report-producing
marking pass visits original expressions once; entity memoization prevents
expression-function or initializer visits from multiplying that count. Global
generation does not append another warning pass to this retained report.
The fixed warning schema fits 1,024 bytes and has only one filename field:
reserve `63 * 1024 = 64,512` bytes, plus at most
`63 * floor(4096/5) = 51,597` package-prefix bytes.

The existing package hidden-output and metadata bounds are unchanged. Functions
add no writable formals or hidden outputs. The old ordinary package filename
allowance has enough slack for the independent actual conversions; warning
filenames are charged separately. String/Image remains excluded from routine
bodies, so expression-function logical definitions add no Image translation.

## Combined ledger

| Item | Local subprogram report | Package/Main report |
| --- | ---: | ---: |
| Historical combined bound | 49,279,744 | 254,557,666 |
| Larger direct-call edge allowance | 943,872 | Already included |
| Independent Integer actual conversions | 4,194,304 | 4,194,304 |
| Reassociation fixed schemas | 64,512 | 64,512 |
| Reassociation package filenames | — | 51,597 |
| **Successor bound** | **54,482,432** | **258,868,079** |

The shared Main arithmetic bucket becomes 31,886,848 bytes, including warnings
from programs without user functions. The package's older edge increment is
removed from its test formula because the updated common subprogram term
already contains that allowance. Runtime and null reports retain their existing
separate bounds. No parser or buffer constant changes.

## Validation and limits

Managed Linux run `20261130T171827-0363a6a5fed7` passed the three selected
arithmetic/schema methods in `tests/test_capacity.py` on CPU 6. Its source
snapshot was the isolated documentation worktree at `724f82fc40` with the
updated test file, whose bytes match the feature branch. The native compiler
was not invoked. Original events, input hashes and output are in the
[evidence packet](evidence/scalar-expression-calls-444-20261130/README.md).

The first selector, `20261130T171801-04204e30e7a8`, accidentally selected the
whole class. Its same three arithmetic methods passed; two compiler-dependent
methods errored because the isolated worktree had no compiler binary. That run
remains failed. The corrected selection claims only the three intended methods,
not a full module, suite or new native assurance checkpoint.

The [producer observations](evidence/scalar-expression-calls-444-20261130/deep-expression-functions/README.md)
corroborate source coverage, termination and direct dependencies. Their guarded
expression case also shows a substantial solver-time increase. Report capacity
does not settle the separate E2 obligation concerning enriched proof context,
visible refinement, split goals and actual-source correspondence. The
[December 3 delivery checkpoint](scalar-expression-calls.md#delivery-assurance-and-validation)
retains the subsequent successful implementation and applicability checks on
its recorded inputs. The [external-review response](reviews/review-c266f90cd0-gemini-response.md)
tracks the pending procedure-output proof repair and its required validation;
the retained capacity argument does not establish that repair.
