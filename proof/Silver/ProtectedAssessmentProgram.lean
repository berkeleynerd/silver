module

public import Silver.ProtectedAssessment

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Assess
open Driver (Job)
open PackageBindings

/-! The file operands, Read_Unit selectors and ordered guards of Assess.
Paths are relative to the private workspace. Only the validity of physical
paths is supplied by the installation. The source, metadata, stem and
receipt tests are evaluated here. -/

def Input.variable : Input → List Char
  | .main => driver_chars% "Main"
  | .mainPhase => driver_chars% "Main_Phase_One"
  | .packageFinal => driver_chars% "Unit_File"
  | .packagePhase => driver_chars% "Unit_Phase_One"
  | .model => driver_chars% "Model"

def finalFile (main : Bool) : Input := if main then .main else .packageFinal
def phaseFile (main : Bool) : Input := if main then .mainPhase else .packagePhase

inductive Guard
  | present | metadata | declaration | directory | stem | samePackage
  | valid (file : Input)

def Guard.test (unit : Job) (dir : Directory) : Guard → Prop
  | .present => unit.analysis.packageInfo.protectedObject ≠ {}
  | .metadata => completeMetadata (text unit.sources) unit.analysis.packageInfo = true
  | .declaration => hasMainDeclaration (text unit.sources) unit.analysis.packageInfo = true
  | .directory => dir.validPath Driver.Gate.directory = true
  | .stem => 0 < (Ali.stem unit).length ∧ (Ali.stem unit).length ≤ maxSourceLength
  | .samePackage => packageFile unit = String.ofList (Ali.stem unit) ++ ".ads"
  | .valid file => dir.validPath (file.path unit) = true

def Guard.render : Guard → List Char
  | .present => driver_chars% "Info.Protected_Object /= Packages.No_Name"
  | .metadata => driver_chars% "Packages.Complete_Metadata (Source, Info)"
  | .declaration => driver_chars% "Packages.Has_Main_Declaration (Source, Info)"
  | .directory => driver_chars% "Silver_Platform.Valid_Path (Report_Directory)"
  | .stem => driver_chars% "Package_Stem'Length in 1 .. Packages.Max_Source_Length"
  | .samePackage => driver_chars% "Metadata.Package_File (Source, Metadata.For_Main (Info)) = Stem & \".ads\""
  | .valid file => driver_chars% "Silver_Platform.Valid_Path (" ++ file.variable ++ [')']

def guardText (indent : Nat) (guards : List Guard) : List Char :=
  List.intercalate ('\n' :: List.replicate indent ' ' ++ driver_chars% "and then ")
    (guards.map Guard.render)

/-- Both ALI invocations share the evolving receipt. Their selector also
chooses the phase-one and final input, checksum and release registers. -/
def invokeUnit (main : Bool) (indent : Nat) : List Char :=
  let label := if main then driver_chars% "Main" else driver_chars% "Unit"
  driver_chars% "Read_Unit (" ++ (finalFile main).variable ++ driver_chars% ", " ++
    (phaseFile main).variable ++ driver_chars% ", " ++
    (if main then driver_chars% "True" else driver_chars% "False") ++
    driver_chars% ", Source, Stem, P, Obj, Info,\n" ++ List.replicate indent ' ' ++
    driver_chars% "Main_Functions, Main_Procedures, Evidence, " ++ label ++
    driver_chars% "_Checksum, " ++ label ++ driver_chars% "_Release, Good);"

structure Program where
  outer : List Guard
  inner : List Guard
  first : Bool
  second : Bool
  completeTests : List Check
  workOrder : Input

def program : Program :=
  ⟨[.present, .metadata, .declaration, .directory, .stem],
   [.samePackage, .valid .main, .valid .mainPhase, .valid .packageFinal,
    .valid .packagePhase, .valid .model], true, false, checks, .model⟩

def Program.inputs (_ : Program) (unit : Job) (dir : Directory) : Ali.Files :=
  let load := fun file : Input => dir.bytes (file.path unit)
  ⟨load (finalFile true), load (phaseFile true), load (finalFile false), load (phaseFile false)⟩

def Program.enabled (p : Program) (unit : Job) (dir : Directory) : Prop :=
  (∀ guard ∈ p.outer, guard.test unit dir) ∧ (∀ guard ∈ p.inner, guard.test unit dir)

def Paths (unit : Job) (dir : Directory) : Prop :=
  dir.validPath Driver.Gate.directory = true ∧ ∀ file : Input, dir.validPath (file.path unit) = true

theorem enabled_iff {unit : Job} {dir : Directory} (paths : Paths unit dir) :
    program.enabled unit dir ↔ ready unit := by
  simp only [Program.enabled, program, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, Guard.test, paths.1, paths.2, true_and, and_true, ready, and_assoc]

abbrev PairReader := Bool → Bool → Job → Ali.Files → Ali.Result
abbrev ModelReader := List Char → Why.Owner → Why.File → Option Bool

/-- Projection through Last_Receipt on the resolved branch. A false Good
from the first call prevents the second. A false Complete_Units prevents
the work-order read. A failed model read leaves Model_Checked false.
Each of those failures makes the Assessment expression unresolved. -/
def Program.execute (p : Program) (readPair : PairReader) (readModel : ModelReader)
    (unit : Job) (dir : Directory) : Option Receipt := by
  classical
  exact
    if p.enabled unit dir then
      let pair := readPair p.first p.second unit (p.inputs unit dir)
      if pair.mainGood then
        let completeUnits := ∀ test ∈ p.completeTests, test.holdsFor unit.analysis.packageInfo pair
        if completeUnits then
          (readModel (p.workOrder.path unit).toList (owner unit)
            (dir.order (p.workOrder.path unit))).map (finished pair.receipt)
        else none
      else none
    else none

theorem execute_eq {unit : Job} {dir : Directory} {readPair : PairReader} {readModel : ModelReader}
    (paths : Paths unit dir)
    (ali : readPair true false unit (units unit dir) = Ali.readUnits unit (units unit dir))
    (why : readModel (Input.path unit .model).toList (owner unit) (model unit dir) =
      Why.read (owner unit) (model unit dir)) :
    program.execute readPair readModel unit dir = read unit dir := by
  classical
  have same : program.inputs unit dir = units unit dir := rfl
  have modelFile : dir.order (program.workOrder.path unit) = model unit dir := rfl
  have enabled := enabled_iff paths
  simp only [Program.execute, enabled, same, modelFile, read, extract]
  simp only [program, ali, why, complete]
  cases (Ali.readUnits unit (units unit dir)).mainGood <;> simp

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Assess
