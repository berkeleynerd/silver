module

public import Silver.ProtectedAliWords
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Packages.ProtectedObjects.Locking PackageBindings
open Driver (Job)

/-! Input to the projection. GNAT serializes one set of direct external names
per owner and one locking representative per caller of this particular object.
A group is not a Silver graph. In addition to package and runtime calls it can
include calls among Main's own locals, including between the two local tables.
The writing of the bytes, including all ignored ALI sections, is specified below. -/

/-- Distinct ranges of Symbol, with zero kept separate from package ordinal
one. Absence of a resolution represents Unknown. -/
inductive Symbol
  | caller (who : Caller)
  | root
  | fn (ordinal : Nat)
  | proc (ordinal : Nat)
  | runtime (op : Names.Operation)
  deriving DecidableEq

def ordinals (size : Nat) (make : Nat → Symbol) := (List.range size).map (fun i => make (i + 1))

def packages (unit : Job) :=
  ordinals unit.analysis.packageInfo.routines.length (fun i => .caller (.routine i))

def locals (unit : Job) :=
  ordinals unit.analysis.mainFunctions.items.length .fn ++
  ordinals unit.analysis.mainProcedures.items.length .proc

def owners (unit : Job) (main : Bool) : List Symbol :=
  if main then .caller .main :: locals unit else .root :: packages unit

def symbols (unit : Job) : List Symbol :=
  [.caller .main, .root] ++ packages unit ++ locals unit ++
    [.runtime .output, .runtime .partialOutput, .runtime .argument, .runtime .validity, .runtime .reject]

def spelling (unit : Job) (span : NameSpan) : Bytes :=
  if validName (text unit.sources) span then
    ((text unit.sources).slice span.first (span.after - 1)).bytes.map fun b => Char.ofNat (lowercase b)
  else []

def unitName (unit : Job) : Bytes := (Driver.packageName unit.sources unit.analysis.packageInfo).toList
theorem package_spelling {ctx : Context} {sources : ApplicationUnits.Bundle} (host : Driver.Host)
    (reading : Reading ctx sources) :
    spelling (Driver.job host reading) ⟨reading.metadata.nameFirst, reading.metadata.nameAfter⟩ =
      unitName (Driver.job host reading) := by
  have valid := completeMetadata_valid reading.metadata_complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have name : validName (text (Driver.job host reading).sources)
      ⟨reading.metadata.nameFirst, reading.metadata.nameAfter⟩ = true :=
    valid.2.1
  unfold spelling unitName Driver.packageName
  rw [ite_eq_left name, String.toList_ofList]
  rfl

def stem (unit : Job) : Bytes := (Driver.stem (Driver.packageName unit.sources unit.analysis.packageInfo)).toList
def separator : Bytes := driver_chars% "__"
def protectedSuffix : Bytes := driver_chars% "T__"
def localPrefix : Bytes := driver_chars% "main__"
def ioPrefix : Bytes := driver_chars% "silver_io__"
def argsPrefix : Bytes := driver_chars% "silver_arguments__"
def mainName : Bytes := driver_chars% "main"

def objectName (unit : Job) : Bytes :=
  unitName unit ++ separator ++ spelling unit unit.analysis.packageInfo.protectedObject

def externalName (unit : Job) : Symbol → Bytes
  | .caller .main => mainName
  | .root => unitName unit
  | .caller (.routine id) =>
    let info := unit.analysis.packageInfo
    (if id ≤ info.protectedRoutineCount then objectName unit ++ protectedSuffix
     else unitName unit ++ separator) ++ spelling unit (info.routineAt id).specName
  | .fn id =>
    let item := FunctionBindings.signature unit.analysis.mainFunctions id
    localPrefix ++ spelling unit ⟨item.first, item.after⟩
  | .proc id =>
    let item := ProcedureBindings.signature unit.analysis.mainProcedures id
    localPrefix ++ spelling unit ⟨item.first, item.after⟩
  | .runtime op =>
    (match op with
     | .output | .partialOutput => ioPrefix
     | _ => argsPrefix) ++ op.name.toList

/-- External names are the actual expanded names of distinct declarations.
No bit about the presence of a call in the Silver tables occurs here. -/
structure Identities (unit : Job) : Prop where
  unique : ∀ a ∈ symbols unit, ∀ b ∈ symbols unit, externalName unit a = externalName unit b → a = b
  widths : ∀ s ∈ symbols unit, (externalName unit s).length ≤ maxWord
  singleton : (objectName unit).length ≤ maxWord

structure Capacities (unit : Job) : Prop where
  complete : completeMetadata (text unit.sources) unit.analysis.packageInfo = true
  unitWidth : (unitName unit).length ≤ maxSourceLength
  stemWidth : (stem unit).length ≤ maxSourceLength
  packageSize : unit.analysis.packageInfo.routines.length ≤ maxRoutines
  functionSize : unit.analysis.mainFunctions.items.length ≤ FunctionBindings.maxFunctions
  procedureSize : unit.analysis.mainProcedures.items.length ≤ ProcedureBindings.maxProcedures

theorem Capacities.size {unit} (names : Capacities unit) : (symbols unit).length ≤ unknown := by
  simp only [symbols, packages, locals, ordinals, List.length_append, List.length_map,
    List.length_range, List.length_cons, List.length_nil, unknown]
  have h := names.packageSize
  have f := names.functionSize
  have p := names.procedureSize
  omega

/-- The native symbol ranges and U/D name lengths are derived from the
accepted source. They are not obligations on a tool exporting files. -/
theorem capacities {ctx : Context} {sources : ApplicationUnits.Bundle} (host : Driver.Host)
    (reading : Reading ctx sources) : Capacities (Driver.job host reading) := by
  refine ⟨reading.metadata_complete, ?_, ?_, ?_, ?_, ?_⟩
  · change (unitName (Driver.job host reading)).length ≤ maxSourceLength
    simp only [unitName, Driver.packageName, String.toList_ofList,
      List.length_map, ApplicationUnits.Native.SourceValue.slice, text,
      List.length_take, List.length_drop, Driver.job, Driver.select]
    have used := reading.represented.2.1
    omega
  · simp only [stem, String.length_toList, Driver.stem]
    split
    · exact Nat.le_trans (by assumption) (show 64 ≤ maxSourceLength by decide)
    · decide
  · change reading.metadata.routines.length ≤ maxRoutines
    rw [reading.metadata_source.2.2.2.2.1]
    exact (reading.program.mainDomains reading.valid).2.2.1.2.2.2.2.2.1
  · change (ctx.answer sources reading.represented).mainFunctions.items.length ≤ _
    have accepted := reading.accepted
    rw [Context.answer, ApplicationAdmission.Native.analyzeBody_meaning] at accepted ⊢
    simp only [Context.locals, ApplicationNative.Locals.set_get_same] at accepted ⊢
    exact (ApplicationAdmission.analyzeApplication_post reading.represented accepted).2.2.2.2.1.1
  · change (ctx.answer sources reading.represented).mainProcedures.items.length ≤ _
    have accepted := reading.accepted
    rw [Context.answer, ApplicationAdmission.Native.analyzeBody_meaning] at accepted ⊢
    simp only [Context.locals, ApplicationNative.Locals.set_get_same] at accepted ⊢
    exact (ApplicationAdmission.analyzeApplication_post reading.represented accepted).2.2.2.2.2.1

def fnStart (unit : Job) (id : Nat) := (FunctionBindings.signature unit.analysis.mainFunctions id).first
def procStart (unit : Job) (id : Nat) := (ProcedureBindings.signature unit.analysis.mainProcedures id).first

/-- Sorts of original call sites retained by the producer. A call to a
closed local carries its strict physical order, never an ordinal comparison
between unrelated tables. Calls to a package slot still have to pass
Source_Edge. Runtime targets still have to pass Source_Bound. -/
inductive Site (unit : Job) (main : Bool) : Symbol → Symbol → Prop
  | packageCall {who id} : Site unit main (.caller who) (.caller (.routine id))
  | runtime {who op} : Site unit main (.caller who) (.runtime op)
  | localRuntime {id op} : Site unit main (.proc id) (.runtime op)
  | mainFunction {id} : main = true → Site unit main (.caller .main) (.fn id)
  | mainProcedure {id} : main = true → Site unit main (.caller .main) (.proc id)
  | functionCall {owner id} : main = true → fnStart unit id < fnStart unit owner →
      Site unit main (.fn owner) (.fn id)
  | procedureFunction {owner id} : main = true → fnStart unit id < procStart unit owner →
      Site unit main (.proc owner) (.fn id)
  | procedureCall {owner id} : main = true → procStart unit id < procStart unit owner →
      Site unit main (.proc owner) (.proc id)

structure Group where
  owner : Symbol
  count : Bytes
  targets : List Symbol
  locking : Option Nat

structure Document where
  hash : Bytes
  timestamp : Bytes
  bodyTail : Line
  specTail : Line
  groups : List Group

structure Exports where
  main : Document
  packageUnit : Document

structure Files where
  main : Bytes
  mainPhaseOne : Bytes
  packageFinal : Bytes
  packagePhaseOne : Bytes

def Exports.groups (e : Exports) := e.main.groups ++ e.packageUnit.groups

def Exports.target (e : Exports) (owner target : Symbol) : Bool :=
  e.groups.any fun g => decide (g.owner = owner ∧ target ∈ g.targets)

def Exports.calls (e : Exports) (who : Caller) (id : Nat) : Bool :=
  e.target (.caller who) (.caller (.routine id))
def Exports.locks (e : Exports) (who : Caller) : Bool :=
  e.groups.any fun g => decide (g.owner = .caller who) && g.locking.isSome
/-- Locking rows survive independently of direct-edge optimization. In
particular, a protected call in a static false branch may have only this row. -/
def Exports.lockTarget (e : Exports) (who : Caller) (id : Nat) : Bool :=
  e.groups.any fun g => decide (g.owner = .caller who ∧ g.locking = some id)

theorem Exports.lockTarget_iff (e : Exports) (who id) :
    e.lockTarget who id = true ↔ ∃ g ∈ e.groups, g.owner = .caller who ∧ g.locking = some id := by
  simp only [lockTarget, List.any_eq_true, decide_eq_true_eq]

def LockSource (unit : Job) (e : Exports) : Prop :=
  ∀ who id, e.lockTarget who id = true → Direct unit.analysis.packageInfo who id

def Exports.runtimeCalls (e : Exports) (who : Caller) (op : Names.Operation) : Bool :=
  e.target (.caller who) (.runtime op)
def Exports.localRuntimeCalls (e : Exports) (id : Nat) (op : Names.Operation) : Bool :=
  e.target (.proc id) (.runtime op)

def Exports.receipt (e : Exports) : Receipt :=
  ⟨false, e.calls, e.locks, e.runtimeCalls, e.localRuntimeCalls, false, false⟩

theorem Exports.unset (e : Exports) :
    e.receipt.completeUnits = false ∧ e.receipt.modelChecked = false ∧ e.receipt.modelCeiling = false :=
  ⟨rfl, rfl, rfl⟩

theorem Exports.call_iff (e : Exports) (who id) :
    e.receipt.calls who id = true ↔ ∃ g ∈ e.groups,
      g.owner = .caller who ∧ Symbol.caller (.routine id) ∈ g.targets := by
  simp only [receipt, calls, target, List.any_eq_true, decide_eq_true_eq]

theorem Exports.lock_iff (e : Exports) (who) :
    e.receipt.locks who = true ↔ ∃ g ∈ e.groups,
      g.owner = .caller who ∧ g.locking.isSome = true := by
  simp only [receipt, locks, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem Exports.runtime_iff (e : Exports) (who op) :
    e.receipt.runtimeCalls who op = true ↔ ∃ g ∈ e.groups,
      g.owner = .caller who ∧ Symbol.runtime op ∈ g.targets := by
  simp only [receipt, runtimeCalls, target, List.any_eq_true, decide_eq_true_eq]

theorem Exports.local_iff (e : Exports) (id op) :
    e.receipt.localRuntimeCalls id op = true ↔ ∃ g ∈ e.groups,
      g.owner = .proc id ∧ Symbol.runtime op ∈ g.targets := by
  simp only [receipt, localRuntimeCalls, target, List.any_eq_true, decide_eq_true_eq]

structure Registered (unit : Job) (g : Group) : Prop where
  /-- The representative names an authentic protected action. -/
  represents : ∀ id, g.locking = some id →
    (∃ who, g.owner = .caller who) ∧ Symbol.caller (.routine id) ∈ symbols unit ∧
    holds unit.analysis.packageInfo (.routine id) = true
  /-- GNAT registers the singleton for every caller retaining a protected
  call, even if a different target on that object is its representative. -/
  covers : ∀ id, Symbol.caller (.routine id) ∈ g.targets →
    holds unit.analysis.packageInfo (.routine id) = true → g.locking.isSome = true

structure DirectSet (unit : Job) (main : Bool) (g : Group) : Prop where
  owner : g.owner ∈ owners unit main
  canonical : Numeral g.count g.targets.length
  distinct : g.targets.Nodup
  active : g.targets ⊆ symbols unit
  sites : ∀ target ∈ g.targets, Site unit main g.owner target
  locking : Registered unit g

def hexadecimal (c : Char) : Bool :=
  isDigit c || decide ('a' ≤ c ∧ c ≤ 'f') || decide ('A' ≤ c ∧ c ≤ 'F')

structure Inventory (unit : Job) (main : Bool) (doc : Document) : Prop where
  eight : doc.hash.length = 8
  hex : ∀ c ∈ doc.hash, hexadecimal c = true
  bodyFields : doc.bodyTail ≠ []
  specFields : main = false → doc.specTail ≠ []
  census : (doc.groups.map Group.owner).Perm (owners unit main)
  once : (doc.groups.map Group.owner).Nodup
  rows : ∀ g ∈ doc.groups, DirectSet unit main g

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
