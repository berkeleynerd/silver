# Independent review of the application analysis result

**I accept the static Analysis_Result repair at `fdcc21d6530ba30bba519aab0b80d62f9f497efb` under #479/#480.** Its immediate parent is `9e0ca21fa47658fdb4563e026e212521919d7704`, and its proof tree is `35e5958fb6a8601f1eadfc14240d1c5eb28ae51d`. The failure was identified at `ab844752e704e91621f5d986eced77cabdd47a92`. The intervening parent changes two earlier proof witnesses. The four files changed by the reviewed commit are `ApplicationAdmissionPackageComposition`, `ApplicationAdmissionSourceChecks`, `ApplicationAdmissionSourceShape` and `ApplicationPackageMainSourceShape`. The lead selected GPT-6.2 Astra at Max for this independent static review. The runtime model and effort were unavailable for independent inspection.

## Source declaration and invalid result

The donor's `ApplicationAdmissionSourceShape.analysisRecord` omits `Main_Direct_Uses`, `Main_Own_Direct_Uses` and `Main_IO_Loaded`. The native declaration in `src/silver_output_profile.ads:116` has ten fields. The two sets default to `Silver_Names.No_Operations`, and the I/O flag defaults to `False`. `Invalid_Analysis` uses the component defaults. The Ada specification SHA-256 is `8857e34c0843f2975518a09441b49c8e04b0895a85c692cf9b3a3f599541fc35`.

I compared each physical line 116–128 with its corresponding text and tokens at `OutputSpecCertificate.lean:709`. I also extracted the unique declaration and constant from the Ada file and compared them independently with the candidate literals. `SourceDeclarations.recordDeclaration` starts at `record` and retains `end record`, dropping the final semicolon. `Source.declaration` starts after the constant name and colon. Hashes below use the lower-case tokens joined by one ASCII space.

| Extraction | Tokens | SHA-256 |
| --- | ---: | --- |
| Complete native record and corrected candidate | 67 | `1a1c83e5a2c9d3444e0534050c56dcf5f9dc959d7d7d3bb1c0e397b365912ef6` |
| Donor's stale record literal | 49 | `71f6ffc5eb3e3b057623f7dd2f1a8f85e26af31338a588293171b7118d705521` |
| Native invalid constant and candidate | 9 | `bc840db3d8bc143fda959a4c961cb8de017fd1bc5d22e87bbddfdb45e10657cd` |

`ApplicationAdmission.AnalysisResult` represents both sets and the separate Boolean. Its `invalidAnalysis := {}` supplies all ten defaults. The candidate's `Checked.invalidReport` states that the I/O flag and the two bits at every `Names.Operation` are false. This covers output, partial output, argument, validity and reject. Ada's packed Boolean array and `No_Operations := (others => False)` appear in `src/silver_names.ads:8`. The authoritative package check reaches `NamesOperationSetSource.Checked` through `ApplicationPackageBodiesSourceChecks`, `ApplicationPackageCurrentBodiesSource` and `NamesSourceBridge`. The two changed source-shape modules have 153 and 290 Silver modules in their respective import closures. Both exclude the Output spec and body certificates and the Names spec certificate. The four-file patch adds no import.

## Accepted results and consumers

| Observation | Physical and typed evidence |
| --- | --- |
| Main's own direct uses | `src/silver_output_profile.adb:11081` unions the frame's direct uses with the completed scan's direct uses. `ScalarInitializerPackageMainFooter.Uses.eval/render`, `footer` and `ScalarInitializerPackageMainEquations.acceptedResult` select the same inputs. |
| The whole unit's direct uses | Native `Procedures.Unit_Uses (Owner_Uses, Frame.Procedures)` adds the direct uses of the local procedures. `ProcedureBindings.unitUses_member` characterizes each bit by ownership or membership in any stored procedure's direct effects. An uncalled local procedure can therefore contribute to this field. |
| I/O context | Native line 11094 stores `Context_Clauses.IO_With or Context_Clauses.Arguments_With`. The typed footer selects those two flags. `PackageMain.result` passes their disjunction to `finish`. `PackageMain.Completed.returned` identifies the accepted result with the entire returned record. |
| Final application guard | At native lines 11173–11179, the rejected branches return `Invalid_Analysis`, and success returns the full `Package_Main_At` result. The guard checks acceptance, unit spans and the package, function and procedure metadata. The proposed `checkedResult_disposition` ranges over arbitrary callees, bundles and input results, including rejected inputs carrying nonempty masks or a true I/O flag. Its two implications select whole-record equality in both cases. |
| Public results | `PackedNative.functions` installs the current typed `PackageMain.invoke`. Its `after_charges` compares full results across arbitrary scratch stores. `ScalarWorkerPackedApplication.callees` also selects that typed invocation with physical worker readers, and its `analyze` compares complete results on every representable bundle. `PackedNative.aliases` gives record equality for `Analyze` and `Analyze_Model`. The two membership functions return the acceptance bit. |
| Reports | Package-mode `Compile` maps the three fields into `Main_Context.Owner_Direct_Uses`, `.Direct_Uses` and `.IO_Loaded` at `src/silver.adb:158`. The raw, text and mixed report paths use this context. The command checks `Analysis.Accepted` before calling `Compile` at line 755. The library probe uses the same three associations at `tests/library_reports_probe.adb:87`. |

The candidate adds `ApplicationPackageMainSourceShape.Meaning.acceptedReports`. For arbitrary metadata, frame, loaded flag, output scan and operation, it states both pointwise mask equations and equality to the supplied loaded flag. `checked_meaning` composes these with the execution equation for the same current evaluator. `ScalarInitializerApplicationUnitSource.original_main_call` obtains that meaning for the packed calls from the authoritative Main source.

## Retained Main model

`ApplicationPackageMainExpressions.bodyCommands` constructs a seven-field `ApplicationNativeCore.Expr.analysisValue`. Its evaluator defaults the three report fields, as does the retained `ApplicationPackageMainModel.acceptedResult`. `ApplicationPackageMainEquations.mainBody_meaning` compares this evaluator with its own model. In `ApplicationPackageOriginalSourceAssurance.Imports.native`, the Main library comes from `imports.main`. `ApplicationPackageSourceBridge.InterpretedSource.main_call` and `ApplicationPackageNativeWrapperCalls.nativeMain_eq` use that same library on both sides. The actual shared checks in this conditional instance apply to the outer wrapper and declaration readers.

The authoritative Main theorem, `ApplicationPackageMainSourceChecks.actual_meaning`, instead names `ScalarFunctions.Initializers.PackageMain.eval` and `PackageMain.result`. The current physical path uses precisely that tree. This trace confines the seven-field expression to the retained model. The concrete failure here is the stale declaration equality under #479/#480.

## Validation scope

I verified private validation join `a7ffe5a7843d59df38d1c3e3402167c83d26247c`. Its proof, native and scripts trees match the donor. Its native and scripts trees are `8818d1b2a6f3f867103163e850a1bb262daf2347` and `ec6d97e3724967d8028bd36ad75d0a0c1372f27c`. Within those three trees its diff from the preceding join `6a5709a7585b3015579317e7c9ff77bb64441730` comprises the four Analysis_Result modules plus `ScalarProcedureCheckedActual` and `SequenceNativeState` from the intervening proof commit.

This review used source inspection, static token comparison and Git object inspection. Focused kernel results for the four changed modules and `ApplicationPackageMainSourceChecks`, `ApplicationPackageSourceActual`, `ScalarInitializerPackedNativeCalls`, `ScalarInitializerApplicationUnitSource` and `ScalarExpressionCurrentSourceEndpoints` were pending for this donor. Complete Lean assurance was also pending. The previous `Checked_Actual` and parser direct-uses reviews retain their own reviewed inputs and outcomes.
