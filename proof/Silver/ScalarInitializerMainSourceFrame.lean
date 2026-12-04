module

public import Silver.ScalarInitializerMainSourceReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed MainWalk ApplicationPackageMain

/-- The defining offset of each unqualified scalar stays in the original
Main unit. Qualified public imports may have earlier defining offsets. -/
structure SourceFrame (p : MainWalk.Program) (s : MainWalk.Cursor) : Prop extends NativeFrame p s where
  first : p.file.first ≤ s.parser.position
  origins : ScalarsFrom p.file.first s.parser.scalarNames

private theorem objectOrigins {file arguments state before context scope readers value}
    (source : StoredObject.ReadBy file arguments state before context scope readers value)
    (bounded : state.position ≤ file.prefixBytes.length + 1) (first : file.first ≤ state.position)
    (prior : ScalarsFrom file.first state.scalarNames) :
    ScalarsFrom file.first (value.control file state (scope.caller context before)).scalarNames := by
  cases value with
  | integer r =>
    have read := readIntegerDeclaration_iff.mp source
    have start := (newNameAllowed_span _ _ _ _ _ (IntegerHeader.prefix read.visible).1).1
    have name : r.head.name.first = skipAt file.prefixBytes state.position := by rw [read.header]; rfl
    apply prior.append
    change file.first ≤ r.head.name.first
    rw [name] at start ⊢
    exact Nat.le_trans first (skipAt_advances _ _ bounded (Nat.ne_of_gt start))
  | array _ | boolean _ | text _ _ => exact prior

private theorem typeScalars {text arguments state kind next}
    (read : readMainType text arguments state = some (kind, next)) : next.scalarNames = state.scalarNames := by
  dsimp only [readMainType] at read
  split at read
  · rename_i selected
    cases read
    rw [array_type_declaration_fields (array_type_declaration_sound _ _ _ selected)]
  · split at read
    · rename_i selected
      cases read
      have source := subtype_declaration_sound _ _ _ selected
      generalize eq : subtypeDeclarationAt text state arguments = final at source ⊢
      cases source
      rfl
    · contradiction

theorem SourceFrame.next {p : MainWalk.Program} {s next row checks} (prior : SourceFrame p s)
    (step : Step p s next row checks) (before : Ready p s) (after : Ready p next)
    (advance : s.parser.position < next.parser.position) (bounded : next.parser.position ≤ p.file.prefixBytes.length + 1) :
    SourceFrame p next := by
  refine ⟨prior.toNativeFrame.next step before after bounded, Nat.le_trans prior.first (Nat.le_of_lt advance), ?_⟩
  cases step with
  | object r _ => exact objectOrigins r.property prior.valid.1 prior.first prior.origins
  | typeDecl selected => exact (typeScalars (MainDispatch.choose_source selected)) ▸ prior.origins
  | @ordinary next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at ok ⊢
    rw [(observed.installed original ok).2.2.2.2.2.2.2.2]
    change ScalarsFrom d.file.first s.parser.scalarNames
    exact unit ▸ prior.origins
  | @procedure next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at ok ⊢
    rw [(observed.successfulEnding ok).2.2.2.2.2.2.2.2]
    change ScalarsFrom d.file.first s.parser.scalarNames
    exact unit ▸ prior.origins
  | @expression body next original selected =>
    obtain ⟨rfl, _⟩ := MainDispatch.choose_source selected
    rw [original.installed]
    exact prior.origins

end Silver.ScalarFunctions.Initializers.MainPhysical
