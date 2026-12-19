module

public import Silver.ScalarWorkerPrefix
public import Silver.ApplicationPackageDeclarationsFormalIteration
public import Silver.ApplicationPackageSignatureCursorBounds

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.DeclarationOrder

open Compose Compose.Expressions PackageBindings ApplicationPackageNames ApplicationPackageObjectRows
open ApplicationPackageDeclarations FormalSpanRead

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- For a single-formal routine this is exactly the shared formal pool
slot installed by the declaration reader, including its two name bounds. -/
structure Window (params : List Formal) (slot lo hi : Nat) : Prop where
  present : slot - 1 < params.length
  first : lo ≤ (params.getD (slot - 1) {}).specName.first
  after : (params.getD (slot - 1) {}).specName.after ≤ hi

theorem Window.widen {params slot lo hi stop} (w : Window params slot lo hi) (later : hi ≤ stop) :
    Window params slot lo stop := ⟨w.present, w.first, Nat.le_trans w.after later⟩

theorem Window.extend {params slot lo hi extra} (w : Window params slot lo hi)
    (more : params <+: extra) : Window extra slot lo hi := by
  obtain ⟨tail,rfl⟩ := more
  have previous : (params ++ tail).getD (slot - 1) {} = params.getD (slot - 1) {} := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left w.present]
  exact ⟨by have := w.present; rw [List.length_append]; omega, by rw [previous]; exact w.first,
    by rw [previous]; exact w.after⟩

structure Progress (text : Source) (previous : Metadata) (lower cursor : Nat) (info : Metadata)
    (item : Routine) (slot count : Nat) : Prop where
  routines : info.routines = previous.routines
  params : previous.parameters <+: info.parameters
  live : item.specFirst ≠ 0
  origin : item.specFirst = skipAt text lower
  entered : item.specName.after ≤ cursor
  bounded : cursor ≤ text.length + 1
  one : count = 1 → Window info.parameters slot item.specName.after cursor

abbrev Current (text : Source) (previous : Metadata) (lower cursor : Nat) (s : SignatureState) :=
  Progress text previous lower cursor s.info s.item s.formalStart s.formalCount

theorem Progress.advance {text previous lower cursor info item slot count next}
    (h : Progress text previous lower cursor info item slot count)
    (later : cursor ≤ next) (endAt : next ≤ text.length + 1) :
    Progress text previous lower next info item slot count :=
  ⟨h.routines, h.params, h.live, h.origin, Nat.le_trans h.entered later, endAt,
    fun one => (h.one one).widen later⟩

def Iteration (text : Source) (previous : Metadata) (lower : Nat) : SignatureStep → Prop
  | .returned result => result.header.position = 0
  | .ready s | .next s => Current text previous lower s.header.position s

private theorem finish (text : Source) (previous : Metadata) (lower before : Nat) (s : SignatureState)
    (prior : Current text previous lower s.header.position s) :
    Iteration text previous lower (finishFormal modelSignatureCalls text before s) := by
  dsimp only [finishFormal]
  split
  · rename_i closed
    have window := fixed_window (by decide) (show fixedAfter text s.header.position ")" false ≠ 0 from closed)
    exact prior.advance (Nat.le_of_lt window.1) window.2
  · split
    · rfl
    · rename_i continues
      have written : fixedAfter text s.header.position ";" false ≠ 0 := by
        change ¬ fixedAfter text s.header.position ";" false ≤ before at continues
        omega
      have window := fixed_window (by decide) written
      exact prior.advance (Nat.le_of_lt window.1) window.2

private theorem store (text : Source) (previous : Metadata) (lower before : Nat) (s : SignatureState)
    (first last : Nat) (direction : ProcedureBindings.Mode) (mark : PackageTypeResult)
    (prior : Current text previous lower before s)
    (initial : s.formalCount = 0 → s.formalStart = s.info.parameters.length + 1)
    (start : before ≤ first) (named : first < last) (typed : last < mark.after)
    (bounded : mark.after ≤ text.length + 1) :
    Iteration text previous lower (storeFormal modelSignatureCalls text false before s first last
      (s.info.parameters.length + 1) direction mark) := by
  let f : Formal :=
    {specName := ⟨first,last⟩, specTypeName := mark.name,
      kind := mark.kind, bounds := mark.bounds, typeIdentity := mark.identity, mode := direction}
  let header := appendFormal {s.header with position := mark.after} ⟨first,last⟩ mark direction
  let info := {s.info with parameters := s.info.parameters ++ [f]}
  change Iteration text previous lower
    (if header.position = 0 then .returned ⟨info,header⟩ else
      finishFormal modelSignatureCalls text before {s with info, header, formalCount := s.formalCount + 1})
  split
  · assumption
  · rename_i ok
    have same : header.position = mark.after := append_position _ _ _ _ ok
    apply finish
    change Progress text previous lower header.position info s.item s.formalStart (s.formalCount + 1)
    rw [same]
    have head := Nat.le_trans prior.entered start
    refine ⟨prior.routines, prior.params.trans ⟨[f], rfl⟩, prior.live, prior.origin,
      Nat.le_trans head (Nat.le_of_lt (Nat.lt_trans named typed)), bounded, ?_⟩
    intro one
    rw [initial (by omega)]
    have lookup : info.parameters.getD (s.info.parameters.length + 1 - 1) {} = f := by
      simp [info, List.getD_eq_getElem?_getD]
    exact ⟨by simp [info], by rw [lookup]; exact head, by rw [lookup]; exact Nat.le_of_lt typed⟩

private theorem typed (text : Source) (previous : Metadata) (lower before : Nat) (s : SignatureState)
    (first last : Nat) (prior : Current text previous lower before s)
    (initial : s.formalCount = 0 → s.formalStart = s.info.parameters.length + 1)
    (start : before ≤ first) (named : first < last) :
    Iteration text previous lower (readFormalType modelSignatureCalls text false before s first last
      (s.info.parameters.length + 1)) := by
  let direction := FormalSpanRead.mode text last
  let mark := packageTypeAt text s.header s.info direction.1
  change Iteration text previous lower
    (if direction.1 = 0 ∨ s.item.kind = .function ∧ direction.2 ≠ .input then
      .returned (rejectedSignature s.info) else
      if mark.after = 0 then .returned (rejectedSignature s.info)
      else storeFormal modelSignatureCalls text false before s first last
        (s.info.parameters.length + 1) direction.2 mark)
  split
  · rfl
  · rename_i permitted
    split
    · rfl
    · rename_i written
      have words := mode_window (show direction.1 ≠ 0 from fun absent => permitted (.inl absent))
      have typeName := type_window words.2 written
      exact store _ _ _ _ _ first last direction.2 mark prior initial start named
        (Nat.lt_trans words.1 typeName.1) typeName.2

private theorem named (text : Source) (previous : Metadata) (lower before : Nat) (s : SignatureState)
    (first last : Nat) (prior : Current text previous lower before s)
    (initial : s.formalCount = 0 → s.formalStart = s.info.parameters.length + 1)
    (start : before ≤ first) (name : first < last) :
    Iteration text previous lower (readFormalName modelSignatureCalls text false before s first last
      (s.info.parameters.length + 1)) := by
  dsimp only [readFormalName]
  split
  · rfl
  · split
    · assumption
    · exact typed _ _ _ _ _ first last prior initial start name

theorem iteration (text : Source) (previous : Metadata) (lower : Nat) (s : SignatureState)
    (prior : Current text previous lower s.header.position s) :
    Iteration text previous lower (signatureStep modelSignatureCalls text false s) := by
  dsimp only [signatureStep]
  split
  · rfl
  · rename_i allowed
    split
    · rfl
    · have valid : validName (metadataText text)
          ⟨skipAt text s.header.position, nameAfter text (skipAt text s.header.position)⟩ = true :=
        Bool.of_not_eq_false (fun absent => allowed (by simp only [modelSignatureCalls, absent, Bool.not_false]))
      have name := (ApplicationPackageNames.Native.validName_domain valid).2
      have advanced := skipAt_advances text _ prior.bounded (Nat.ne_of_gt name.1)
      refine named _ _ _ _ _ _ _ ?_ ?_ advanced name.2.1
      · refine ⟨prior.routines, prior.params, prior.live, prior.origin, prior.entered, prior.bounded, ?_⟩
        intro one
        change s.formalCount = 1 at one
        simp [one]
        exact prior.one one
      · intro zero
        change s.formalCount = 0 at zero
        simp [zero]

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.DeclarationOrder
