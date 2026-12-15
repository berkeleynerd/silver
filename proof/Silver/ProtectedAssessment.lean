module

public import Silver.ProtectedAli
public import Silver.ProtectedDriverGate
public import Silver.ProtectedWhyOrder

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open PackageBindings Packages.ProtectedObjects.Locking

namespace Assess
open Driver (Job)

/-- File names are relative to the one private proof workspace. The
directory, five valid paths, successful byte I/O and stability of those
files are infrastructure conditions. Missing Why input is a separate
case, requiring a successful absence check. -/
inductive Input | main | mainPhase | packageFinal | packagePhase | model

def Input.head : Input → String
  | .main => "/main~1.ali"
  | .mainPhase => "/phase1/main~1.ali"
  | .packageFinal => "/"
  | .packagePhase => "/phase1/"
  | .model => "/main.gnat-json"

def Input.indexed : Input → Bool
  | .packageFinal | .packagePhase => true
  | _ => false

def extension := "~1.ali"

def Input.path (unit : Job) (file : Input) : String :=
  Driver.Gate.directory ++ file.head ++
    if file.indexed then String.ofList (Ali.stem unit) ++ extension else ""

structure Directory where
  validPath : String → Bool
  bytes : String → Ali.Bytes
  order : String → Why.File

def units (unit : Job) (dir : Directory) : Ali.Files :=
  ⟨dir.bytes (Input.path unit .main), dir.bytes (Input.path unit .mainPhase),
    dir.bytes (Input.path unit .packageFinal), dir.bytes (Input.path unit .packagePhase)⟩

def model (unit : Job) (dir : Directory) : Why.File := dir.order (Input.path unit .model)

def owner (unit : Job) : Why.Owner := ⟨unit.sources, unit.analysis.packageInfo.mainName.first⟩

/-- The four conjuncts of the assignment to Complete_Units. The
main-unit guard is evaluated before the second Read_Unit. -/
inductive Check | good | checksum | release | locks

def active (info : Metadata) : Caller → Prop
  | .main => True
  | .routine id => 0 < id ∧ id ≤ info.routines.length

def Check.holdsFor (info : Metadata) (pair : Ali.Result) : Check → Prop
  | .good => pair.packageGood = true
  | .checksum => pair.mainHash = pair.packageHash
  | .release => pair.mainRelease = pair.packageRelease
  | .locks => ∀ who, active info who →
      (∃ id, holds info (.routine id) = true ∧ pair.receipt.calls who id = true) →
        pair.receipt.locks who = true

def checks := [Check.good, .checksum, .release, .locks]

def complete (info : Metadata) (pair : Ali.Result) : Prop :=
  ∀ test ∈ checks, test.holdsFor info pair

theorem complete_exact {unit : Job} {files exports}
    (fmt : Ali.Format unit files exports) (hash : exports.main.hash = exports.packageUnit.hash)
    (bound : Receipt.SourceBound unit.analysis exports.receipt)
    (sizes : Ali.Capacities unit) (source : Ali.LockSource unit exports) :
    complete unit.analysis.packageInfo (Ali.readUnits unit files) := by
  rw [Ali.readUnits_exact fmt bound sizes source]
  simp only [complete, checks, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Check.holdsFor, true_and, hash, fmt.sameVersion]
  rintro who _ ⟨id, action, called⟩
  exact fmt.locked who id called action

def finished (r : Receipt) (required : Bool) : Receipt :=
  {r with completeUnits := true, modelChecked := true, modelCeiling := required}

/-- Successful projection of the native final branch. An incomplete
unit pair cannot reach Read_Model. Its default status leaves the first
assessment guard false. A failed model read likewise cannot resolve. -/
def extract (unit : Job) (dir : Directory) : Option Receipt := by
  classical
  exact
    let pair := Ali.readUnits unit (units unit dir)
    if pair.mainGood = true ∧ complete unit.analysis.packageInfo pair then
      (Why.read (owner unit) (model unit dir)).map (finished pair.receipt)
    else none

theorem extract_exact {unit : Job} {dir exports ceiling}
    (fmt : Ali.Format unit (units unit dir) exports) (hash : exports.main.hash = exports.packageUnit.hash)
    (bound : Receipt.SourceBound unit.analysis exports.receipt)
    (sizes : Ali.Capacities unit) (source : Ali.LockSource unit exports)
    (issued : Why.Emitted (owner unit) (model unit dir) ceiling) :
    extract unit dir = some (finished exports.receipt ceiling) := by
  have done := complete_exact fmt hash bound sizes source
  have pair := Ali.readUnits_exact fmt bound sizes source
  have ok : (Ali.readUnits unit (units unit dir)).mainGood = true := by rw [pair]
  rw [extract, ite_eq_left ⟨ok, done⟩, pair, Why.read_exact issued]
  rfl

/-- The graph is the ALI graph. Installing the two successful checks
and model flag can neither add nor remove a path. -/
theorem reaches {info r required who} :
    Receipt.Reaches info (finished r required) who ↔ Receipt.Reaches info r who := by
  constructor
  · intro path
    induction path with
    | locked marked => exact .locked marked
    | via pos bound call _ ih => exact .via pos bound call ih
  · intro path
    induction path with
    | locked marked => exact .locked marked
    | via pos bound call _ ih => exact .via pos bound call ih

/-- On the Main view, Package_File checks the original package name.
It is independent of the file name supplied by the driver. -/
def packageFile (unit : Job) : String :=
  let info := unit.analysis.packageInfo
  let span : NameSpan := ⟨info.nameFirst, info.nameAfter⟩
  if validName (text unit.sources) span then
    Driver.stem (String.ofList (Ali.spelling unit span)) ++ ".ads"
  else ""

def ready (unit : Job) : Prop :=
  let info := unit.analysis.packageInfo
  let stem := Ali.stem unit
  info.protectedObject ≠ {} ∧ completeMetadata (text unit.sources) info = true ∧
    hasMainDeclaration (text unit.sources) info = true ∧
    0 < stem.length ∧ stem.length ≤ maxSourceLength ∧
    packageFile unit = String.ofList stem ++ ".ads"

theorem ready_of_mode {ctx : Context} {sources : ApplicationUnits.Bundle}
    (host : Driver.Host) (reading : Reading ctx sources)
    (selected : mode (Driver.job host reading).analysis = true) :
    ready (Driver.job host reading) := by
  have valid := completeMetadata_valid reading.metadata_complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have name : validName (text sources) ⟨reading.metadata.nameFirst, reading.metadata.nameAfter⟩ = true :=
    valid.2.1
  have present : reading.metadata.protectedObject.first ≠ 0 := by
    change mode (ctx.answer sources reading.represented) = true at selected
    simpa only [mode, reading.accepted, Bool.true_and, decide_eq_true_eq, Reading.metadata] using selected
  refine ⟨(owner_present reading).mp present, reading.metadata_complete, (selected_owner reading selected).2.2,
    ?_, (Ali.capacities host reading).stemWidth, ?_⟩
  · simp only [Ali.stem, String.length_toList, Driver.stem]
    split
    · simp only [validName, Bool.and_eq_true, decide_eq_true_eq] at name
      simp only [Driver.job, Driver.select, Driver.packageName, String.length_ofList,
        ApplicationUnits.Native.SourceValue.slice, List.length_map, List.length_take, List.length_drop,
        text, Reading.metadata] at name ⊢
      omega
    · decide
  · have ok : validName (text (Driver.job host reading).sources)
        ⟨(Driver.job host reading).analysis.packageInfo.nameFirst,
          (Driver.job host reading).analysis.packageInfo.nameAfter⟩ = true := name
    simp only [packageFile, ok, ↓reduceIte, Ali.stem, String.ofList_toList]
    change Driver.stem (String.ofList (Ali.spelling (Driver.job host reading)
      ⟨reading.metadata.nameFirst, reading.metadata.nameAfter⟩)) ++ ".ads" = _
    rw [Ali.package_spelling host reading]
    simp only [Ali.unitName, String.ofList_toList]

/-- Successful receipt projection from Assess, including its outer
source guards. No report or compiler status is an input. -/
def read (unit : Job) (dir : Directory) : Option Receipt := by
  classical
  exact if ready unit then extract unit dir else none

end Assess
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
