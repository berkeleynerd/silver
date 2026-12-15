# PR #513 addendum on physical component declarations

**Component finding closed for #417, #509 and #510 at this scope.** I compared
`3139e1ecd8a8879997d3466434497674b852d861` with clean local
`5cd94615316ad2ce3676d47a52d16e7d4d94d0ca` in `tmp/pr513-components-417`.
The Oracle scope and assumptions of `endpoint-component-review-513.md` apply.
Only two Lean files changed under `proof/Silver/`.

- `ProtectedDeclarationPhysical.lean` lines 99–180 preserve the same
  `Control.Transfer` and store on both forms of loop exit. The component
  step still substitutes the worker result on the incoming inner frame,
  including a failed attempt. Lines 199–230 separate entry, member, private
  boundary and finish equalities. Lines 234–282 use them around the same
  two loops with the original premises, return continuation and metadata.
- `ProtectedPhysicalComponents.lean` lines 35–64 qualify the declaration
  procedure, arguments, callbacks and result. The selected physical worker
  still realizes the enclosing `protectedSpec` on every state in the derived
  domain. No acceptance premise or rejection behavior changed.

I matched the three receipt hashes in `lead-lean-513-components.json` and
both changed files' committed bytes to the source and workspace hashes of
Linux x86-64 run `20261213T053517-bb3c7c0f158c`. Both modules appear in its
audit log. Lean 4.34.1 built `Silver.ProtectedPhysicalComponents` and passed
the axiom audit with one worker, one thread, CPU 7 and 8192 MiB configured.
This was an incremental focused run with no kernel recheck.
`ProtectedCurrentSourceSafety` was outside its audited modules. Endpoint
validation and full integration remain separate.

Inspection ran 05:36:57–05:37:31 UTC on 2026-12-13 (34 seconds), with shell
affinity 0–7 and a 65,536 KiB stack limit. GPT-6.3 Astra Max was selected.
Live backend, effort, tokens, cost and separate CPU telemetry were unavailable.
I launched no builds, proofs, tests or workers and made no tracked changes.
