# Independent review of static declaration headers for #444 and #470

I inspected repair commit `11519c7eee953ba8c57f8ffa578fc319e8a88c97`. The delivery comparison was `27ba2a1f11dc1e540ce29fe2dfa21aeb1208e67c`.

**Single-file and packed Main.** Both public entry points pass the selected `PhysicalWorkers` to `readDeclarations`. Its four static declaration arms now pass that same worker to the array-type bounds, subtype constraint, Integer declaration header and array-object bounds and singleton choice. Closed function and procedure locals also pass it to their Integer header. `Declaration.read_eq` compares every arm before selection, including failures. The array proof supplies both the parser state and the resulting interval cells. [Single entry][single] · [Packed Main][packed] · [Declaration arms][arms] · [Arm equality][equality] · [Closed locals][closed]

**Native call arguments.** `Scalar_Constraint_At` and `Array_Type_Declaration_At` evaluate the lower and upper Integer reads before the guard. The repair specializes `lib.integer.expressionAt` to the default frame at both computed cursors, including zero. Anonymous array bounds and one-element associations instead pass the actual interval cells with elaboration enabled. Equality of the observed static fields suffices for the complete array declaration result even with nonsingleton cells. The reached parser supplies the validity of its separate initial-value list. [Default reads][defaults] · [Array observations][array] · [Reached parser][reached]

The source gates inspected were `Compose.SourceBridge.actual_expressions`, `actual_array_type_helpers`, `actual_boolean_array_helpers`, `MainDispatch.actual_checked`, `NativeInteger.actual_checked` and `ClosedPhysical.Source.actual_checked`. They bind the declaration bodies to `Source.outputBodyTokens`. [Compose gates][compose] · [Dispatch gate][dispatch] · [Object gates][objects]

**Packed follow-through.** The specification still selects `subtypeDeclarationAt` for exports. The package-object Integer constraint still selects `scalarConstraintAt` with implicit empty array metadata, the post-hiding frame’s scalar names and the mark’s bounds. That call precedes the initializer in specification exports, private globals and completion locals. The global repair agent owns these comparisons through the full specification, Unit and completion results, including early returns and partial metadata. [Specification calls][spec] · [Object calls][object] · [Native constraint][native] · [Completion calls][completion]

I reviewed source and call paths on Linux x86_64. I ran no Lean validation. The final pinned-source recheck ran from 00:00:41 to 00:01:39 UTC on 2026-12-03, following the initial trace. The selected reviewer setting was GPT-6 Astra at Max effort. Runtime model, effective effort, token use and cost were unavailable.

[single]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerSinglePublic.lean#L14
[packed]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerPackedPublic.lean#L12
[arms]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerDeclarationCalls.lean#L67
[equality]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerDeclarationScan.lean#L39
[closed]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerDeclarationClosed.lean#L30
[defaults]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerStaticBounds.lean#L32
[array]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerStaticArrayHeaders.lean#L21
[reached]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerDeclarationScan.lean#L100
[compose]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ComposeSourceChecks.lean#L40
[dispatch]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarInitializerMainSourceChecks.lean#L26
[objects]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarInitializerObjectSourceChecks.lean#L22
[spec]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ApplicationPackageDeclarationsExecution.lean#L97
[object]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ApplicationPackageDeclarationsModel.lean#L137
[native]: https://github.com/berkeleynerd/silver/blob/11519c7eee/src/silver_output_profile.adb#L9941
[completion]: https://github.com/berkeleynerd/silver/blob/11519c7eee/proof/Silver/ScalarWorkerPackageCompletion.lean#L22
