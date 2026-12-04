# Review: #464 expression-function producer contract (read-only, HEAD `257ec7797f`)

I ran nothing and changed nothing. One limit on verification: `gnat2why-subprograms.adb`, `gnat2why-expr.adb` and the Why3 driver files were not in `inputs/vendor`, so design.md's anchors into them are unchecked. Everything below rests on the supplied files and the retained SMT task.

## Verdict

1. **Q1:** The analysis is correct. The formal projection goes through unchanged, but the premise's documented justification does not reach the enriched tasks. Claiming completion under today's wording would silently enlarge the premise.
2. **Q2:** The all-binder Why model and split-task relation are not needed and would not close the Q1 gap. One extra source constructor into the existing `Definition` reuses every existing theorem.
3. **Q3:** No frozen rule gives any scheduled prover an already-covered task for Main-local chains or chains inside a package body. A rule does exist for Main calling package completions.
4. **Q4:** No CLI or configuration control omits the defining equations. The only mechanism is an author annotation, which the Oracle excludes.

## Q1 — physical applicability

**Formal layer.** `tools.prove` takes only the erased list (`proof/Silver/Current.lean:228`, `ApplicationPackageOriginalToolAssurance.lean:217`). `boundedProofCompletes` quantifies over any fragment list (`Current.lean:265`, package `:234`). A `.path` refinement is equality (`PredicateChecks.lean:46`), and scalar schemas carry intervals only (`IntegerChecks.lean:15-31`). Lean cannot express a defining axiom, so no theorem changes.

**Physical layer.** An erased list does not determine a solver task, so the premise necessarily reads "the portfolio completes on whatever the pinned producer generates for admitted source". That nominally covers any new admission. The documents call it an explicit, unproved premise (`docs/assurance.md:1320-1333`, `docs/trusted-boundary.md:43`, `Current.lean:249-251`).

**What was justified for calls.** Only the modular form: calls expose the declared result interval (`assurance.md:146-147`, `language.md:689-694`).

**What the producer adds.** I verified design.md's SMT citations:
- Unguarded quantified definitions for F1–F27 (`inputs/cvc5-…smt2:233-238`, `250-257`).
- Guarded range axioms (`:223-231`).
- A triggerless quantified guard, a ground guard and the call-site body equality in the goal (`:750-756`).

**Narrowest delta.** Existing tasks already carry irrelevant hypotheses such as path conditions and assignment equalities, bounded by the 63-operator budget. Splitting is also not new: the ordinary check split in two as well (`inputs/matched-producer-review.md:23`). What is new:
- quantified, triggered definitions with guards;
- depth that scales with the author's call chain and is charged to no budget;
- a body equality at each call.

Admitting #464 with `assurance.md:146-147` unchanged would make that sentence false about what the solver sees. Stating the extension explicitly is possible, but it is an owner decision, not something derivable.

## Q2 — smallest sufficient repair

An expression function is the degenerate case of the existing `Definition` (`ScalarFunctionDefinition.lean:66-74`): empty locals, empty body, `result := E`.

- `Definition.check` (`:130-140`) reduces to the return check over the full formal domain.
- `Definition.obligations` (`ScalarFunctionComposition.lean:97-104`) reduces to `actualObligations`.
- `DefinitionsChecked`, `checked_definitions_safe` and `definitions_obligations_discharge` (`:45-48`, `:93-95`, `:122-129`) apply verbatim, including unused bodies and earlier-only ordering.
- `Program.checks_fragment` and `admitted_fragment` follow unchanged.

**Source work.** `FunctionBodySource` has one constructor today (`FunctionBodySource.lean:32-50`). Add an `expression` constructor that reads the actual `is (E);` bytes via `ParameterFramesAt` and `ActualAt` at entry facts, yielding `sourceFunctionDefinition signature [] [] [] [] [] returned`. `sourceFunctionDefinition_checked` is already parametric in scan and positions (`FunctionBodyMeaning.lean:22-45`). You also need alternative-uniqueness, the recognizer equation and certificate, and the package-completion analogue. I did not check whether `BodyTailAt` accepts the empty instantiation directly or needs a small generalization.

**Constraints preserved.**
- Source identity: the reading is over the original bytes; the empty lists are a model, not a rewrite.
- Full declared domains, unused bodies and termination: carried by the existing theorems above.
- Named actuals: the #462 call reading is reused.
- Package state: the existing capture frame is reused.
- Visibility: Lean is modular everywhere, so it never relies on body visibility.
- No result oracle: callers use ranges proved by `Environment.Valid`.

**Why the proposed models are unnecessary.**
- Defining axioms and guards are hypotheses, not emitted checks. `generationFaithful` constrains emitted checks only (`Current.lean:263-264`); their truth is GNATprove soundness, already trusted.
- The contract's unit is the check record, not the split leaf (`gnat_expl.ml:152-157`, `gnat_checks.ml:598-617`). That resolves the one-sided-inequality concern without a side relation.
- No Lean file models Why3 today. A hand transcription of the OCaml would be a new unverified correspondence (`oracle.md:27`) with no consumer in either `ToolContract`.

The producer account still needs a written addition: body route, termination witness, call post and closure rule. The repository's own fixtures support unchanged check classes (`docs/evidence/scalar-expression-calls-444-20261130/expression-function-producer/producer-review.md:11,15,17`).

## Q3 — frozen rules

| Rule | Anchor | Effect |
| --- | --- | --- |
| VC theory imports the axiom closure of every referenced symbol | `why-inter.adb:585-650`, `737-739` | Pulls in definitions of transitive expression callees |
| Closure filter | `why-atree-modules.adb:4634-4694` | Recursion only; empty for Silver |
| Refinement mask | `why-atree-modules.adb:428-435`, `spark_util-subprograms.adb:991-996` | Removes the definition when the completion is not visible |
| Hiding | `why-inter.adb:1288-1340` | Annotation-driven only |
| Guard elimination | `eliminate_gnatprove_guard_epsilon.ml:81-83`, `110-111` | Adds hypotheses |
| Split strategy (Per_Check) | `gnat_checks.ml:284-288`, `gnat_split_conj.ml:316-325` | Goal side only; context kept |
| Scheduling | `gnat_checks.ml:714-724` | Same goal to each prover in order; only step conversion differs (`gnat_config.ml:586-593`) |

**Affected primitives:** leaves whose path contains a call to a visible expression function with a call-bearing body. For these, no attempt is reduced. The captured task shows cvc5 received the full context.

**Main calling a package completion:** the mask gives a sufficient plan for "already covered". Evidence present is the mask source only. Still to confirm:
- the `Standard` program post carries no body equality;
- the retained package translation has no `__def_axiom` in Main's theories.

Both are readable from retained artifacts without a new run.

## Q4 — controls

Nothing in `help.txt` or `configuration.adb:788-1039` hides expression bodies.

- **`Hide_Info`**: pragma or aspect only, and it needs an entity and a scope (`spark_definition-annotate.ads:252-278`, `.adb:2857-2877`). Excluded by `oracle.md:5-6,11`.
- **`--function-sandboxing=off`**: removes guards, keeps every equation, and relaxes a vendor safeguard for the whole language.
- **`--proof=`, `--prover=` order, `--steps`**: none of these alters the context. Reordering provers would rest on one fixture.
- **`--why3-conf`**: could only help through a bespoke driver or transformation. No registered transformation in the supplied files drops these axioms, so this would be a new framework.
- **`--limit-*`, `--no-global-generation`**: these would suppress or falsify obligations.

## Recommendations and severity

- **`severity: blocker`** (for #464 admission; `type: decision`). The completion claim cannot be made for expression-function chains inside the existing boundary. Options for the owner:
  - **(a) Defer #464** and deliver the rest of #444. This changes no premise, and block bodies express the same semantics. I recommend this as the default.
  - **(b) Narrow the feature** with an explicit, documented restriction, in the style of the xor rule. Candidates are call-free bodies, or completions not called inside their own package body.
  - **(c) Admit the full feature** with an explicit premise extension. I advise against it: the first probe already exhausted the primary prover.
- **`severity: medium`.** Drop `visible_definition_agrees`, `split_goal_from_source` and `ScalarExpressionProducerSplit` from the plan.
- **`severity: low`.** If the feature is admitted, correct `assurance.md:146-147` and `trusted-boundary.md:319-324`, and record the wall-clock exposure: one cvc5 attempt ran 501 s under `--timeout=0`.
- **`severity: info`.** Run the two package/Main confirmations above.

**Current-main defects:** none identified. I did not inspect `main` separately; this rests on the block-body control, whose translation has zero defining axioms (`inputs/matched-README.md:45-47`).

**Completable inside the boundary:** the source constructor, reuse of the Lean obligations, and the written producer account.

## Uncertain

- The unsupplied anchors: body route, program post, the Refine/Standard selector, and why F0 alone appears as a direct definition.
- Whether dependency-based pruning runs, and what Z3 and Alt-Ergo actually receive. Only `Pdecl.meta_depends` handling is visible (`split_goal.ml:493-511`).
- The context a caller sees for a call-free expression function, which option (b) depends on.
- Portfolio behaviour across the family. There is one cvc5 exhaustion and one Z3 success; this shows neither failure nor completion in general.

## Disagreement with design.md

Its factual account checks out wherever I could verify it. I disagree with three points:

- It calls the two producer lemmas "minimal". They serve neither the contract nor the open question, as design.md itself half-concedes.
- It frames closure as finding a membership or search-preserving argument. Under the documented boundary, completion is an assumption, so the real choice is scope restriction or explicit extension.
- It omits the one sub-family where a frozen rule does apply: Main calling package completions.
