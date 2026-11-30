# Independent native span-contract correspondence review

The read-only `review_native_span_correspondence` subthread accepted the exact
inputs below with no blocking findings, including the authorized two-header
source-leaf extraction. The review took place on November 28, 2026, against
repair branch baseline `9f9c19418e`, native source commit
`7febe95accc53ada7eb8729f05824bb6e84ede78`, the unchanged new model and the exact
prepared header/pin candidates. This is source and proof review; the remaining
validation gates below are separate.

The selected settings were `gpt-6-astra`, Max, under the repository's critical
proof/source-correspondence policy. The reviewer could not independently expose
live model/effort, elapsed time, token usage or cost. No measurements are inferred.

## Findings and disposition

No blocking findings.

- All five Static consequences cover their full declared domains. Zero and
  rejected cursors remain included; success premises express the conditional
  postconditions. Parser states are unrestricted in these lemmas.
- `readReference_interpreted_static` is sound for arbitrary callees: bounded
  lexical meanings and the existing body equation establish the result without
  assuming the desired consequence. The qualified-name branch preserves the
  necessary bounds.
- The reviewer independently scanned both complete native source blobs. The
  candidate pins match all 101,146 output-body tokens and 1,277 scalar-specification
  tokens. Exactly five headers change; existing preconditions, bodies and Runtime
  predicates remain intact.
- Every expected-header occurrence matches its complete native header. Aggregate
  propositions and structure field inventories remain intact.
- `NativeTypeSpanSourceParts` contains exactly the two complete header equalities.
  Consumers reuse those proofs without weakening their statements. The final
  candidate import graph is acyclic.
- The reviewer independently verified all retained evidence hashes, all 1,772
  captured source hashes and both tool hashes. Run
  `20261128T133053-1229f798b48d` passed the model target with a fresh
  20,202-declaration axiom audit. It captured the old native headers, so it does
  not validate the new actual-source correspondence.

## Exact reviewed proof inputs

All paths are below `proof/Silver/`. At review time, the seven header/source
candidates were stored in `tmp/candidate-<filename>`; the model was already in
its final source path. The SHA256 values identify the content to apply and check.

| File | SHA256 |
| --- | --- |
| NativeTypeSpanContracts.lean | `617828761db3a5684a1989df9e77110b614dd37c8b7e0ee430485b9001809543` |
| NativeTypeSpanSourceParts.lean | `76392903b480758592ebadea1579f98b3ca2b05442f4644a631bf95a5303d54c` |
| ComposeContractSourceCandidate.lean | `3a81d4b6c4c56989f3ab8065176414aae1f35c623ea883c8e9e552fc94590405` |
| ComposeArrayTypeSourceCandidate.lean | `04d4aa58f9be3828db9a2a0b592fe6d8b6c2c5161bdd1289373303b148d39d75` |
| FunctionDeclarationSource.lean | `8b896543a655fde0df09805ec8748a9c20f12bb714e4fd55276991841ab54e27` |
| ScalarReferenceSourceChecks.lean | `39ed9a756e9ea285e2d301cfde521318bce38adbd33d6a9c660e99d57325e6c7` |
| ReviewedOutputShape.lean | `993cf1f2014ea0dfe0cc92c6a91ef5cc2e554d559f19cf5e293374fb8d7dd8e1` |
| ScalarExpressionSourceShape.lean | `b2a7f8d2da96945a14563dde0e511170b0add7edace60911a8fef7eb78550be4` |

## Remaining validation at review completion

Finish the native caller gate; synchronize the exact intended source/proof
closure; check the focused source leaves against the changed native bytes;
then run the authorized combined actual-source and whole-project checks with
fresh coverage/axiom audits. This review establishes no complete #416 assurance
claim. Later validation results belong in the companion README and run packets.

The reviewer made no file edits, workspace mutations, prover runs or GitHub
writes. The harness goal was absent; CLI memory was not updated.
