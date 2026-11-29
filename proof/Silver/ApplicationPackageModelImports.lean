module

public import Silver.ApplicationPackageOriginalSourceAssurance
public import Silver.ApplicationPackageModelImportsLibraries
public import Silver.ApplicationPackageRecursiveModelSource

@[expose] public section

namespace Silver.ApplicationPackageOriginal.Actual
open ApplicationPackages ApplicationPackageBodies ApplicationPackageBodies.Recursive
open Compose Predicate

private def seedBasic : BasicCalls where
  skipAt := Compose.skipAt
  nameAfter := Compose.nameAfter
  takeToken := tokenAfter
  scalarTarget := Predicate.scalarTarget
  booleanTarget := Predicate.booleanTarget
  stateTarget := ApplicationPackageEffects.stateTarget ApplicationPackageEffects.modelCalls
  packageCallAt := ApplicationPackageCalls.packageCallAt ApplicationPackageCalls.modelCalls
  callAssignmentResult := Predicate.callAssignmentResult
  bodyToken text _ scan token := Predicate.bodyToken text scan token
  basicBody text context scan catalog procedures := Predicate.basicBody text context scan catalog procedures
  stateReads := ApplicationPackageEffects.stateReads ApplicationPackageEffects.modelCalls
  packageCallee := ApplicationPackageCalls.packageCallee ApplicationPackageCalls.modelCalls

/-- The projected assertion retains the native argument-name witness. -/
private noncomputable def projectedValidContext (text : Source) (context : ParseContext) : Bool := by
  classical
  exact decide (ApplicationPackageActual.ContextDomain text context)

/-- The seed supplies nonrecursive fields. Installation replaces all three
recursive call symbols before exposing the original source dictionaries. -/
private noncomputable def seed : Readers where
  basic := seedBasic
  statement := {
    takeToken := tokenAfter
    skipAt := Compose.skipAt
    nameAfter := Compose.nameAfter
    forbiddenName := Named.forbiddenName
    nameIs := fun text first after word => Named.nameIs text first after (word.toList.map Char.toNat)
    equalName := Named.equalName
    sameName := fun text => PackageBindings.sameName (ApplicationPackageNames.metadataText text)
    readCondition := fun text context position facts => Predicate.readCondition text context position facts
    stateReads := seedBasic.stateReads
    applicationTail := fun text context input _ stop required catalog procedures =>
      {input with scan := if required then Predicate.readBody text context input.scan stop catalog procedures
        else Predicate.bodyTail text context input.scan stop catalog procedures}
    joinInto := ActiveFlow.join
    arrayTarget := Predicate.arrayTarget
    readArrayAttribute := fun text position names arrays first after range =>
      ScalarExpression.ArrayAttributes.read text position names arrays first after range
    readCountedBound := Predicate.readCountedBound
    widenInto := fun context facts => facts.widen context.scalarNames
    pathJoin := PathFacts.Context.join
    bodyToken := seedBasic.bodyToken
    validContext := projectedValidContext
    validBody := ApplicationPackageCalls.bodyValidCheck
    applicationBasic := applicationBasic seedBasic }
  tail := {
    atBodyStop := Predicate.atBodyStop
    applicationStatement := fun text context input _ catalog procedures =>
      {input with scan := Predicate.statementBody text context input.scan catalog procedures} }
  validFlow := ApplicationPackageCalls.flowValidCheck
  validBody := ApplicationPackageCalls.bodyValidCheck

private noncomputable def installedReaders : Readers :=
  ModelLibraries.recursive.readers (RecursiveModel.raw ModelLibraries.recursive ModelLibraries.leaves.effects seed)

private noncomputable def modelCompletion : ApplicationPackageCompletion.Library where
  objects := ModelLibraries.objects
  signature := {
    call := ApplicationPackageDeclarations.readSignature
    execution := fun _ valid outer framed info completing =>
      (ModelLibraries.objects.names.signature_exec_iff valid outer framed info completing _).mpr rfl }
  routine := ModelLibraries.routine
  leaves := ModelLibraries.leaves
  readers := SourceSyntax.sourceReaders installedReaders
  recursive := RecursiveModel.native_equations ModelLibraries.recursive ModelLibraries.leaves.effects seed
  prior := fun ty _ => ty.default

private noncomputable def modelMain : ApplicationPackageMain.BodyLibraries where
  declarations := ModelLibraries.declarations
  flow := ModelLibraries.leaves.flow
  readers := SourceSyntax.sourceReaders installedReaders
  source := RecursiveModel.native_equations ModelLibraries.recursive ModelLibraries.leaves.effects seed

private noncomputable def mainOther : ApplicationPackageMain.Calls where
  importedPackage := ApplicationPackageMain.IdentityLibraries.modelImported
  samePackageSpelling := ApplicationPackageMain.IdentityLibraries.modelSpelling
  readContext text first packageFirst packageAfter := Names.readContext text first packageFirst packageAfter
  takeToken := tokenAfter
  sparkPragmaAfter := ApplicationPackageNames.sparkPragmaAfter
  importedFrame := ApplicationPackageFrames.importedFrame
  argumentAt := Compose.argumentAt
  readDeclarations := Compose.declarationsAt
  contextOf := Predicate.contextOf
  bodyOf := Predicate.bodyOf
  applicationTail := modelMain.readers.statement.applicationTail
  skipAt := Compose.skipAt
  completed := Predicate.completed

private noncomputable def admissionOther : ApplicationAdmission.Calls where
  allowedSource := ModelLibraries.declarations.identity.output.allowed
  chargeUnit := ApplicationAdmission.chargeUnit
  stateValid := ApplicationPackageFrames.stateValid
  packageSpecification := ApplicationPackageDeclarations.readSpecification ModelLibraries.booleans.condition
  packageBody := ApplicationPackageBodies.readBody ModelLibraries.booleans.condition
    (ApplicationPackageCompletion.LeafLibraries.model (modelCompletion.calls ModelLibraries.booleans.condition))
  packageMain := ApplicationPackageMain.packageMainAt (modelMain.calls mainOther)

/-- A simultaneous, concrete interpretation of every import in the actual
package endpoint. Completion and Main share the same native reader family.
The original source equations hold on every native input. -/
noncomputable def modelImports : Imports where
  completion := modelCompletion
  main := modelMain
  chargeCalls := ModelLibraries.objects.names.shared.composed
  chargeDomain := ModelLibraries.objects.names.shared.domain
  chargeImports := ModelLibraries.objects.names.shared.inherited
  units := ApplicationUnits.modelCalls
  unitSource := ApplicationUnits.model_interpreted
  outputCalls := ModelLibraries.declarations.identity.outputCalls
  output := ModelLibraries.declarations.identity.output
  outputSource := ModelLibraries.declarations.identity.outputSource
  booleans := ModelLibraries.booleans
  recursive := ModelLibraries.recursive
  packageOther := RecursiveModel.packageOther ModelLibraries.recursive ModelLibraries.leaves.effects seed
  packageInterpreted := rfl
  mainOther := mainOther
  mainReaders := installedReaders
  mainInterpreted := rfl
  other := admissionOther

theorem model_imports_nonempty : Nonempty Imports := ⟨modelImports⟩

end Silver.ApplicationPackageOriginal.Actual
