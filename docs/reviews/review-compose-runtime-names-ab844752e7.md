# Independent findings on subtype hiding and runtime-name lookup

**Two semantic discrepancies affect #445/#480.** A successful subtype declaration can lose a runtime-package hiding bit on the current physical reader path. Separately, the full audit imports a condition theorem whose two readers give different results on its declared input domain. The retained Compose source witnesses also describe an older `Call_After` signature and body. The current typed lookup has independent, exact source witnesses.

This diagnosis covers `ab844752e704e91621f5d986eced77cabdd47a92` in `tmp/procedure-compose-boundary-445`. The physical `src/silver_output_profile.adb` SHA-256 is `115f4dfaabb9543594b7594e36d6a73dc210ad88e7a7a9d88de9a7fa06af8e8a`. The lead selected GPT-6.2 Astra at Max. Runtime settings were unavailable for independent inspection. I used source, token and Git object inspection. This document records findings before any implementation by the reviewer. Independent repair acceptance and kernel validation are pending.

## A reachable subtype hides the arguments package

Take the 49-character source `subtype Silver_Arguments is Integer range 0 .. 1;`, `Initial_State` and `Arguments => False`. The subtype occupies positions 9–24, with exclusive end 25. The base type occupies positions 29–35, and the semicolon advances the cursor to 50. The initial frame has empty binding tables and clear hiding flags. The bounds are the nonempty interval 0 through 1. Native `New_Name_Allowed` calls `Forbidden_Argument_Name` only when `Arguments` is true. The ordinary forbidden-name enumeration ends in `silver_io` and allows `silver_arguments`. These facts discharge the name and visibility guards on this input. The `silver_io` spelling itself cannot supply this acceptance witness.

At `src/silver_output_profile.adb:2995`, the returned delta preserves the incoming hiding record and ORs each runtime-package name match into its respective flag. This example returns `Arguments_Hidden = True`. The separate `Subtype_Names` update appends the binding, records Boolean-literal hiding, and updates hiding of the five *operation* names. The input name `Silver_Arguments` matches none of those five operations.

At `ComposeDeclarationAdmission.lean:224`, `addSubtypeBinding` returns the original `state.hiding`, so this result has `argumentsHidden = false`. The old typed declaration and `ComposeScalarDenotations.subtypeDeclarationEquation` make the same omission. `ScalarWorkerStaticBounds.subtype` executes that equation with the physical constraint reader, and `subtype_eq` equates its full result with `subtypeDeclarationAt`. `ScalarWorkerDeclarationCalls` selects it in the ordinary declaration worker. `ScalarWorkerPackageSpecification.calls` installs it in the actual specification reader, which passes false for `Arguments`. Native `Context_Of` at line 4354 and Lean `PredicateScanContext.Context.ofScan` copy the two flags into the body context consumed by runtime-package lookup. This establishes a source-observable parser-state difference on a valid native helper input.

The repaired declaration must preserve every unrelated component of the arbitrary incoming hiding record. The two output flags are independently `oldIO || matchesSilverIO` and `oldArguments || matchesSilverArguments`; successful cursor, subtype binding, Boolean-literal flags and all five operation bits retain their native updates. The rejection branch returns the complete invalid state. The typed evaluator, renderer, full-state equations and reached physical reader must cover this same behavior.

## Current Call_After source and callers

Native `src/silver_output_profile.adb:907` takes the whole `Body_Context` and a distinct operand `Mask` defaulting to `Packages.No_Name`. `Local_Hides` checks the context mask, the operand mask and the string, scalar, array, array-type and Boolean name tables. Both comparisons use `Packages.Same_Name`, including its validation of both spans. The short name is hidden by `Local_Hides` or the selected subtype-operation bit. The qualified prefix is hidden by `Local_Hides` or the relevant runtime-package bit. Output and partial output use `IO_Hidden`. Argument, validity and reject use `Arguments_Hidden`.

`ProcedureContextOperations.OperationLookup` shares the `LocalTest` inventory between rendering and evaluation, and `ParseContext.callAfter` supplies the complete context and explicit operand mask. I compared every source token with the existing typed rendering, including the default operand and the native postcondition. SHA-256s use the lower-case tokens joined by one ASCII space.

| Native extraction | Tokens | SHA-256 |
| --- | ---: | --- |
| Specification header and contract | 92 | `ea55a9ecc519f863931ae6098e2382b954cc8304420f576243f78a6ce87edf69` |
| Implementation header | 31 | `c6ff07c66ea0499ca82bf68a8a4fee266885e56e3be733adc8e3818c8e9f26e1` |
| Expression body | 212 | `72577f8857553f93bc46b4e9e6827f8c6d179dff069feacc7328b8688381fad4` |

`OperationLookup.Checked` requires all three equalities on the supplied token stream. `ProcedureContextOperationsSource.actual` instantiates them on the authoritative body. `PredicateSourceChecks.actualSource.operationLookup` carries the result. Native `Primary_Model` and `Read_Primary_Into` pass `Policy.Mask`. The current `PrimaryBody.eval` and `validityAfter` pass `frame.policy.mask`. Native `Basic_Body` uses the default operand for output, partial output and reject. `ScalarProcedureBasicSource` uses the same default for its corresponding guards and returned positions.

The retained `ComposeExpressions.callAfterBody` and `Compose.callAfter` take separate environments and one subtype flag. They supply no qualified-prefix flag to `Names.operationAfter`. The old `ComposeExpressionSourceCandidate` and `ComposeContractSourceCandidate` identify this projected form with the physical declaration or expression. The current candidate gate can use the source-independent `OperationLookup.Checked`, `signature`, `contract` and `rendered`. Its authoritative instantiation already has a separate certificate boundary. A projected helper can have a correspondence claim only where both its local hiding and its qualified-prefix decision agree with the full context for the reached spelling.

For a concrete distinction, take `with Silver_Arguments; Silver_Arguments.Input_Is_Valid`, starting the query at cursor 24. Its qualified prefix spans `[24,40)`, the same name as the context clause at `[6,22)`. With empty local tables, clear hiding and an empty operand mask, lookup advances to 55. Changing only the operand mask to `[6,22)` makes `Local_Hides` true and returns 0. Setting just the context mask to the same span, or just `argumentsHidden` to true, also returns 0. The projected old helper has a single result for these different current inputs.

## False full-domain condition equation

`ScalarInitializerPackageNoCallsPrimary.primary_atom` at lines 46–68 relates the current validity fallback to retained `Predicate.readPrimary` for an arbitrary `ParseContext`. The statement supplies `validityPrimary` without its required operand-mask argument. The proof also omits that argument to `validityAfter`. `Audit.lean:18` imports this module explicitly.

Even supplying the empty operand mask leaves a counterexample. Use the preceding 54-character text as an `OriginalFile.single`, cursor 24, empty object, Boolean and array tables, clear prefix flags and empty masks. The cursor is nonzero and ungrouped. `BareFlags []` is vacuous, and the Boolean-name and array leaves miss. Two allowed input pairs give opposite answers.

| Context | Current validity fallback | Retained right-hand side |
| --- | --- | --- |
| `hasArguments = false`, `procedureEffects = true` | `argumentEffectsAllowed` is true. The qualified query consumes the operation through cursor 55 and produces the two validity outcomes. | `PredicateConditionAdmission.readPrimary` immediately returns `invalidCondition` with cursor 0 at line 315. |
| `hasArguments = true`, `procedureEffects = false`, `argumentsHidden = true` | The qualified prefix is hidden. The resulting condition is invalid with cursor 0. | The projected helper passes its default `prefixHidden = false` to `Names.operationAfter`. The qualified operation advances to 55. |

The explicit mask and arbitrary-context differences belong to the full-domain condition equation. The public physical condition reader already uses the complete operation lookup. The package-global comparison at `ScalarWorkerPackageGlobalCondition.primary_reads` has additional reached-frame and successful closed-reader hypotheses. The general `primary_atom` theorem has neither restriction.

Any current-source reading must retain arbitrary procedure-effect and prefix flags and both mask choices at the relevant callers. A lexical gate alone cannot discharge the conflicting result equalities above. Independent acceptance must check the corrected condition semantics and its full-audit caller, followed by focused current-source and complete assurance evidence on the exact repaired inputs.
