# Text-worker kernel normalization repair (#510)

The complete `ScalarOutputTextWorkerFragment` helper passes on native Linux at
8192 MiB, including all ten original public proofs and a fresh audit of 53,556
declarations. Its five source excerpts and ten public statements remain
byte-for-byte unchanged. The bounded repair is complete; integrated source
assurance and independent review remain with the parent.

## Implementation

- `d363bd2a8b` adds `SourceTokenNormalization`. The generic theorem
  `SourceBridge.expectedTokens_of_characters` separates the complete literal's
  representation, alphabet and lexer equalities. The tactic
  `normalize_expected_tokens` constructs an untrusted character-list candidate
  and kernel-checks `String.toList_ofList` through `mkAuxLemma`. It leaves the
  alphabet and lexer equalities as proof goals; it accepts no computed token
  result. This uses the existing checked witness method from
  `CertificateJoinWitness`.
- `7e485a28fd` adds 36 kernel-checked lexical leaves and composes five complete
  model normal forms: step body (481 tokens), step declaration (333), tail
  declaration (404), expression header (95), expression declaration (412).
- `d093367183` rewrites seven existing fragment proofs through these facts. Both
  worker headers reuse the checked formal-parameter tokens. The remaining three
  original proofs also pass in the complete helper check.

Import `Silver.SourceTokenNormalization` and prove literal lexical equalities
with `normalize_expected_tokens <;> decide +kernel`. The model facts live in
`Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization`,
from `Silver.ScalarOutputTextWorkerNormalization`.

No Ada bytes, source pins, `WorkerSource`/`WorkerContracts` definitions, semantic
branches, declared domains, logical assumptions or proof budgets changed.
The native output body's SHA-256 remains
`72927fee283d829a7305e075618e139ac45e6e39848954aaed70a8aa375f2969`.

## Verification

Each successful run used native `linux-x86_64`, one managed worker, one Lean
thread and an 8192 MiB process limit. OS affinity confined all descendants to
CPU5. Every fresh audit used only `propext`, `Classical.choice`, and `Quot.sound`.

| Complete focused scope | Managed run | Declarations / modules |
| --- | --- | --- |
| Generic helper and initial 25 lexical leaves | `20261212T013325-c1e5a1683ddc` | 614 / 8 |
| All 36 lexical leaves and five model normal forms | `20261212T014219-4dd37d0e43c5` | 47825 / 570 |
| Complete original Fragment helper | `20261212T014335-083066a01217` | 53556 / 594 |

The lexical module initially built in 4.8 seconds after the representation split.
The final complete Fragment build phase took 89.898 seconds and its audit took
4.352 seconds. These are native tool timings, not whole-team/model measurements.

All 748 inputs relevant to the final audited modules, native sources and tooling
match the editor exactly; none are missing or changed. The final normal-form
check likewise matches all 724 relevant captured inputs. The initial lexical
receipt records its earlier matching 162 inputs, before the expression extension.
See the [lexical receipt](protected-text-worker-normalization-510-20261212/lexical-receipt.json),
[normalization receipt](protected-text-worker-normalization-510-20261212/normalization-receipt.json),
and [complete Fragment receipt](protected-text-worker-normalization-510-20261212/fragment-receipt.json).
Full logs and failed records remain in the immutable managed run directories.
These focused successes do not establish complete repository/source assurance;
no new native-prover or macOS validation is claimed.

## Retained diagnosis

- Focus 229, `20261212T010345-3b259d837c5b`, used 16384 MiB and failed a direct
  reflexivity witness for `step_body`, then exhausted kernel memory for both
  declarations. It remains a failed run.
- Diagnostic `20261212T011848-bcae91f5e808` computed exact 481/333/404-token
  equality. That evaluation only ruled out a demonstrated token mismatch; it
  was never substituted for proof.
- `20261212T012541-08671e22e8e9` isolated 25 lexical equalities. Its 345-second
  module build still exhausted 8192 MiB on the 815-character operand update and
  630-character formal-parameter string. Separating literal decoding from
  alphabet and lexer normalization then proved all 25 unchanged statements.
- `20261212T013455-96b9049cfd44` built the initial three normal forms, then failed
  only `expression_declaration` in the complete Fragment module. The parent also
  requested that expression's normal form for `ComposeExpressionHeaderSourcePart`.
  The 95-token header and 412-token declaration were added and checked before
  the final complete Fragment run.

The validator's preexisting experimental fragment, token diagnostic and logs
were preserved in `tmp/text-worker-before-normalization-510/` before replacing
owned files. Other validator files and parent-owned proof jobs were untouched.

## Handoff

The editor is `tmp/protected-physical-specification-510`. The CPU5 validator at
`tmp/protected-initial-values-check-509` is quiescent and all tool sessions are
collected. The parent-owned `ProtectedCurrentPhysicalReads.lean` draft remains
untracked and excluded. The parent owns integration, complete assurance,
independent review, publication and issue closure.

Selected role: Astra Max; live model/effort telemetry was not verified. Model
elapsed-time/token/cost measurements were unavailable. This is implementation
evidence, not independent review. The live harness goal was rechecked as `null`;
CLI memory was unavailable and was not updated.
