module

public import Silver.ScalarInitializerPackageMainResult
public import Silver.ScalarInitializerMainPackage
public import Silver.ScalarInitializerMainHeaderCalls
public import Silver.ScalarInitializerMainBodyEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages ApplicationPackageMain
open ApplicationPackageDeclarations ApplicationPackageFrames

abbrev Tail := Source → ParseContext → ApplicationScan → BodyStop → Bool → Visibility.Catalog → ProcedureBindings.Metadata → ApplicationScan

/-- Package_Main_At reads Text from the incoming packed file. The raw object
arrays are empty in the imported specification frame and after Argument_At. -/
noncomputable def physicalPackageCalls (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle) (body : Tail) : PackageMain.Calls :=
  {helpers := DeclarationLibraries.model other
   readDeclarations := fun text frame arguments info =>
     (readDeclarations (CatalogOperands.fileAt (.packed sources .mainBody) text) ⟨frame, (importedFacts frame).cells⟩ arguments info).control
   applicationTail := body}

attribute [local irreducible] mainStart contextClauses ApplicationPackageFrames.importedFrame argumentAt readDeclarations

/-- On both physical outcomes the declaration scanner receives the selected
argument binding, or exactly the original imported frame if acquisition failed. -/
theorem packageArgumentFrame_eq (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle) (body : Tail)
    (exports : ParserState) (info : PackageBindings.Metadata) :
    PackageMain.argumentFrame (physicalPackageCalls other sources body) sources exports info =
      (if packageArguments other sources exports info then argumentAt (textOf sources) (packageHeader other sources exports info)
        else packageHeader other sources exports info) := by
  let initial := packageHeader other sources exports info
  let bound := argumentAt (textOf sources) initial
  let enabled := (contextClauses (DeclarationLibraries.model other) sources info).argumentsWith
  change (if enabled then (if bound.position ≠ 0 then bound else initial) else initial) =
    (if enabled && decide (bound.position ≠ 0) then bound else initial)
  cases enabled <;> by_cases present : bound.position ≠ 0 <;> simp [present]

private theorem argumentFirst {text : Source} {state : ParserState} (positive : (argumentAt text state).position ≠ 0) :
    (argumentAt text state).dynamicFirst ≠ 0 := by
  have first {after fallback} (parsed : ArgumentAt text state fallback after) : after.dynamicFirst ≠ 0 := by
    cases parsed with
    | argument _ allowed _ _ _ => exact Nat.ne_of_gt (newNameAllowed_span _ _ _ _ _ allowed).1
  obtain ⟨_, parsed⟩ := argument_sound text state positive
  exact first parsed

/-- The specification exports have no process argument. Only the successful
native optional binding can enable argument-sensitive declaration calls. -/
theorem packageArgumentFlag_eq (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle) (body : Tail)
    (exports : ParserState) (info : PackageBindings.Metadata) (absent : exports.dynamicFirst = 0) :
    decide ((PackageMain.argumentFrame (physicalPackageCalls other sources body) sources exports info).dynamicFirst ≠ 0) =
      packageArguments other sources exports info := by
  have none : (packageHeader other sources exports info).dynamicFirst = 0 := by
    unfold packageHeader ApplicationPackageFrames.importedFrame
    dsimp only
    split
    · exact absent
    · rfl
  rw [packageArgumentFrame_eq]
  cases selected : packageArguments other sources exports info with
  | false =>
    change decide ((packageHeader other sources exports info).dynamicFirst ≠ 0) = false
    exact decide_eq_false (fun present => present none)
  | true =>
    have positive : (argumentAt (textOf sources) (packageHeader other sources exports info)).position ≠ 0 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp selected).2
    exact decide_eq_true (argumentFirst positive)

private theorem ioLoaded_eq (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle) (body : Tail)
    (info : PackageBindings.Metadata) :
    let context := contextClauses (physicalPackageCalls other sources body).helpers sources info
    (context.ioWith || context.argumentsWith) = packageIOLoaded other sources info := rfl

attribute [local irreducible] packageHeader packageArguments

theorem declared_eq (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    (body : Tail) (exports : ParserState) (info : PackageBindings.Metadata) (absent : exports.dynamicFirst = 0)
    (present : (PackageMain.argumentFrame (physicalPackageCalls other sources body) sources exports info).position ≠ 0) :
    PackageMain.declared (physicalPackageCalls other sources body) sources exports info = (packageDeclarations other sources exports info).control := by
  let f := OriginalFile.packed sources .mainBody
  let h := packageHeader other sources exports info
  let flag := packageArguments other sources exports info
  let state : State := ⟨h, (importedFacts h).cells⟩
  have bytes : f.prefixBytes = textOf sources := packedText valid
  rw [packageArgumentFrame_eq, ← bytes] at present
  have eq := fromHeader_readDeclarations f info state flag present
  have physical : CatalogOperands.fileAt f (textOf sources) = f := ite_eq_left bytes.symm
  dsimp only [PackageMain.declared]
  rw [packageArgumentFlag_eq other sources body exports info absent, packageArgumentFrame_eq]
  change (readDeclarations (CatalogOperands.fileAt f (textOf sources))
    ⟨if flag then argumentAt (textOf sources) h else h, _⟩ flag info).control = _
  rw [physical, ← bytes]
  exact (congrArg (fun s : State => s.control) eq).symm

def packageBody (sources : ApplicationUnits.Bundle) (read : State) : ScanResult :=
  bodyEntry (.packed sources .mainBody) read read.control.assignedInFunctions false

attribute [local irreducible] packageDeclarations PackageMain.declared

theorem entered_eq (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    (body : Tail) (exports : ParserState) (info : PackageBindings.Metadata) (absent : exports.dynamicFirst = 0)
    (present : (PackageMain.argumentFrame (physicalPackageCalls other sources body) sources exports info).position ≠ 0) :
    PackageMain.entered (physicalPackageCalls other sources body) sources exports info = (packageBody sources (packageDeclarations other sources exports info)).state := by
  unfold PackageMain.entered packageBody bodyEntry
  rw [declared_eq other valid body exports info absent present, packedText valid]
  rfl

def bodyHelpers (other : ApplicationPackageMain.Calls) : ApplicationPackageMain.Calls :=
  {other with contextOf := Predicate.contextOf, bodyOf := Predicate.bodyOf, completed := Predicate.completed}

private theorem scanned_eq (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle) (body : Tail)
    (text : Source) (info : PackageBindings.Metadata) (frame : ParserState) :
    let start : ScanResult := ⟨frame, frame.assignedInFunctions, false⟩
    PackageMain.scanned (physicalPackageCalls (bodyHelpers other) sources body) text info frame =
      body text (contextOf start) (applicationOf (bodyOf start)) .endOnly true (mainCatalog frame info) frame.procedures := rfl

attribute [local irreducible] physicalPackageCalls PackageMain.entered PackageMain.scanned bodyHelpers

/-- The native header, declaration scanner and footer depend only on
the packed unit and the incoming native locals. -/
theorem acceptedPackageFrame (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle}
    (valid : sources.Valid) (body : Tail) (exports : ParserState) (info : PackageBindings.Metadata) (absent : exports.dynamicFirst = 0)
    (ambient : ApplicationNative.Locals)
    (accepted : (PackageMain.invoke (physicalPackageCalls (bodyHelpers other) sources body) ambient sources exports info).accepted = true) :
    let f := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers other) sources exports info
    let start := packageBody sources read
    let calls := physicalPackageCalls (bodyHelpers other) sources body
    let out := body f.prefixBytes (contextOf start) (applicationOf (bodyOf start)) .endOnly true (mainCatalog start.state info) start.state.procedures
    PackageMain.entered calls sources exports info = start.state ∧
      PackageMain.scanned calls (textOf sources) info (PackageMain.entered calls sources exports info) = out ∧
      PackageMain.Completed calls f.prefixBytes info (mainDeclaration calls.helpers sources info) start.state (packageIOLoaded (bodyHelpers other) sources info) out
        (PackageMain.invoke calls ambient sources exports info) ∧
      read.control.position ≠ 0 := by
  rw [PackageMain.invoke_result] at accepted
  obtain ⟨arg, started⟩ := PackageMain.entry_of_acceptance accepted
  have entry := entered_eq (bodyHelpers other) valid body exports info absent arg
  have bytes := packedText valid
  let read := packageDeclarations (bodyHelpers other) sources exports info
  have positive : read.control.position ≠ 0 := by
    rw [entry] at started
    exact fixedAfter_nonzero started
  let start := packageBody sources read
  let calls := physicalPackageCalls (bodyHelpers other) sources body
  have scan : PackageMain.scanned calls (textOf sources) info (PackageMain.entered calls sources exports info) =
      body (OriginalFile.packed sources .mainBody).prefixBytes (contextOf start) (applicationOf (bodyOf start))
        .endOnly true (mainCatalog start.state info) start.state.procedures := by
    unfold calls
    rw [entry, bytes, scanned_eq]
    rfl
  refine ⟨entry, scan, ?_, positive⟩
  rw [PackageMain.invoke_result, ← scan, ← entry, ← ioLoaded_eq (bodyHelpers other) sources body, bytes]
  exact PackageMain.completion accepted

/-- Instantiating the parsed Package_Main_At on its actual sources establishes
the declaration entry, the physical begin frame and the exact body-reader
call. The tail remains arbitrary here, including calls that return rejection. -/
theorem acceptedPackage (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    (body : Tail) {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (framed : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : Packages.RoutineLibrary} (locals : prior.locals = []) (previous : PackageNative.PrefixFacts info prior library)
    (raw : Arguments.Runtime.Arguments) (ambient : ApplicationNative.Locals)
    (accepted : (PackageMain.invoke (physicalPackageCalls (bodyHelpers other) sources body) ambient sources specification.exports info).accepted = true) :
    let f := OriginalFile.packed sources .mainBody
    let h := packageHeader (bodyHelpers other) sources specification.exports info
    let read := packageDeclarations (bodyHelpers other) sources specification.exports info
    let start := packageBody sources read
    let calls := physicalPackageCalls (bodyHelpers other) sources body
    let out := body f.prefixBytes (contextOf start) (applicationOf (bodyOf start)) .endOnly true (mainCatalog start.state info) start.state.procedures
    PackageMain.entered calls sources specification.exports info = start.state ∧
      PackageMain.scanned calls (textOf sources) info (PackageMain.entered calls sources specification.exports info) = out ∧
      PackageMain.Completed calls f.prefixBytes info (mainDeclaration calls.helpers sources info) start.state (packageIOLoaded (bodyHelpers other) sources info) out
        (PackageMain.invoke calls ambient sources specification.exports info) ∧
      ∃ option final rows checks, ChosenArgument f.prefixBytes h (packageArguments (bodyHelpers other) sources specification.exports info) option ∧
        AtBegin (originalMain f info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
          (importedFacts h) (freshStores (publicValues specification.exports)) read final rows checks prior.routines ∧
        PackageNative.PrefixFacts info final.functions library := by
  have absent := specificationArgumentAbsent specified
  obtain ⟨entry, scan, finished, positive⟩ := acceptedPackageFrame other valid body specification.exports info absent ambient accepted
  exact ⟨entry, scan, finished, sourcePackage (bodyHelpers other) valid specified framed typed complete locals previous raw positive⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
