# Physical scalar-library review and response — 2026-12-02

Claude Fable 5.2 Max reviewed the unfinished physical source-library constructor
at `7baa9fd2ad` for #444/#470. The read-only review ran 13:46:14–14:17:17 UTC
on guest CPU 7, with 95 Read, 52 Grep and five Glob calls. The launcher confirmed
the requested model and effort before submitting the prompt, observed only the
requested model, and retained a successful terminal response. No build, proof,
test, experiment or publication was performed by the reviewer. The auxiliary
source facade was explicitly an unvalidated draft outside the frozen checkout.

The [report](report.md) is retained verbatim. The [prompt](prompt.md), source
facade, activation/launch/exit records and compressed transcript preserve its
scope and limits. This is a design review, not final delivery acceptance.
The implementing lead assessed the findings as follows; these responses do not
rewrite the reviewer's findings.

| Finding | Assessment and action | State |
| --- | --- | --- |
| F1a: no-user-call flow domain omits native bounds | Accepted as a delivery blocker. The general Integer body/return domain must include the actual Ada count and scalar-interval type bounds even for default/no-user-call frames. Add the missing facts, derive them from existing valid/empty flows, and prove the scalar atom's typed result on that domain. | Native-domain and return lemma passed `20261202T143109-ce71cdcabd57`; consumer integration remains pending. |
| F1b: catalogue library omits native metadata type | Accepted as a delivery blocker. Carry `Metadata.Typed` in the native input/frame validity and derive it from the actual single and package metadata construction. Prove the user-call return is typed; propagate the fact through consumers rather than adding an unrelated admission restriction. | Native-domain and return lemma passed the same focused run; consumer integration remains pending. |
| F2: provider inhabitance and wording | Accept the distinction between a constructed per-context ToolContract model and a universally inhabited raw physical-worker provider. Correct any wording extending the former claim to the latter. A new unconditional native execution model is unnecessary. The suggested no-user-call witness is useful bounded corroboration, not a substitute for the required F1 proofs. | Documentation/consumer follow-through in progress. |
| F3: callee gates and interpretation classification | Accept. Keep literal and other direct-callee source checks explicit; classify primitive meaning with source interpretation, and preserve the existing counted-loop/Static-contract equivalence. Some direct gates were already drafted after the reviewed commit. | Generic source-gate repair passed `20261202T143257-99adf6e8ef0b`; the complete-file facade remains pending. |
| F4: file floor in raw equations | No functional change. The native equations intentionally cover their native cursor domain; the reached library theorems separately enforce the original file floor. The report found no inconsistency here. | Retained explanatory note. |

F1 is about omitted Ada representation facts in the Lean interface. It does not
justify excluding previously admitted Silver programs or changing runtime
behavior, native solver budgets, the Oracle or trusted external boundaries.
The initial reviewer derivation was not machine-checked; implementation must
establish the repaired return facts over the full actual native domains before
another integrated assurance claim.

The review's first consumer item has a subsequent focused implementation:
`4b606f2788` (integration `6524fab53d`) derives `PackedReaders.ofSource` from
one selected source/execution/native-contract family, including default static
frames. Its passing run `20261202T141139-09bed8d47d6b` predates the F1 domain
repair and must be revalidated after that repair. Main callee inventory and
same-runtime execution joins passed `20261202T141504-53af8fe30a76`; the single
physical-source adapter and package routine complement remain in progress.

All repairs stay inside the existing #470/#465 delivery. Complete native,
Lean/module/source assurance, final regression/Rosetta applicability and
independent final review remain required. No feature completion or merge is
claimed by this response.


## Focused repair checkpoint — 14:39 UTC

`fe04d192a0` (integration `4a7d076f4f`) adds the actual Ada flow/count and
metadata type facts. `ScalarCallPhysicalTypes.user_returned_typed` covers
local/package selections and failure, including cursor, interval, count and
canonical effects. `scalar_atom_typed` covers the scalar result on arbitrary
partial flow storage and mask roles. Run `20261202T143109-ce71cdcabd57`
passed 1,003 jobs and freshly audited 86,794 declarations on Linux, one
automatic worker/thread on CPU 7. The prior failed attempt remains retained.

`a8b66d03a1` (integration `497e28cd17`) moves primitive meaning under execution,
gates the counted user-input interpretation by its native contract, and selects
the literal and other direct callees. Run `20261202T143257-99adf6e8ef0b`
passed with 86,714 audited declarations. These generic source checks are not
a validation of the full-file `actualSources` facade or final consumers.

During consumer assembly the implementing Main proof agent found a separate
model mismatch: initialized nominal-array cells carry narrower intervals than
their full declared component domain, while the old abstract argument check
required equality. The runtime already accepts those actuals. The containment
and capture leaf, a concrete singleton witness and a discriminating admission
test are in `867c4632e0` (integration `88a9ba52d5`). The leaf proofs passed
`20261202T143809-731deefd76d9`, 5,828 declarations; the new admission test and
shared caller integration are still pending. This is an implementing finding,
not an additional claim made by the external reviewer. It remains within the
current #470/#465 delivery and changes no runtime admission rule.


## Consumer follow-through — 15:10 UTC

The F2 wording correction is integrated as `d4fbdf824f`: per-context
ToolContract construction is explicitly distinguished from a universally
inhabited raw physical-worker provider. No new unconditional execution model
or changed trusted boundary is claimed. The F1/F3-aware packed consumer,
catalogue typing and local-initializer checks passed
`20261202T145703-de698e28e4fe` (203,719 declarations). The array containment
caller proofs passed `20261202T143947-6cbe4a9325ef` (75,280 declarations).
Single/Main stored-frame assembly and the authoritative complete-file facade
remain pending, as does the concrete nominal-array admission regression.
