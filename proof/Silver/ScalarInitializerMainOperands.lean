module

public import Silver.ScalarInitializerCharacterInstallation
public import Silver.ScalarInitializerStringOriginal
public import Silver.ScalarInitializerMainPhysical

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PhysicalText
open Occurrence Occurrence.Mixed Predicate Compose NativeText

private theorem stringAtZero (text : Source) (elaborating : Bool) (atom : Nat → Atom) :
    (expression text elaborating atom 0).after = 0 := by
  rw [expression, tail]
  rfl

attribute [local irreducible] NativeTextObjects.stringResult NativeTextObjects.operand textGrammar StringReader.read
  expression ValueAtom.read integerResult reachedSource storedReaders

/-- Obtain the original fixed-length String, including its indexed endpoints,
from the successful declaration. Budget, lexical or other rejection keeps
this Main alternative empty at the original input. -/
theorem stringInstallation {file : OriginalFile} {ctx state before} {s : Scope}
    (original : file.Valid) (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout)
    (same : CatalogOperands.Matched ctx s state) (start : file.first ≤ state.position)
    (bound : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    let native := NativeTextObjects.stringResult (readers file) file.prefixBytes state before.cells s.catalog
    let source := NativeTextObjects.stringValueOf (NativeTextObjects.operand file state before ctx s .string (storedReaders file ctx s state before))
    NativeObjects.StringInstallation file.prefixBytes state arguments native
      (if (NativeTextObjects.string (readers file) file.prefixBytes state before.cells arguments s.catalog).position ≠ 0 then source else NativeText.invalid) := by
  apply NativeObjects.StringInstallation.of_native
  intro allowed
  let c := textObjectContext file.prefixBytes state
  let g := (storedReaders file ctx s state before).integers c ⟨0,0⟩
  let bodies := s.earlier (Packages.initialState ctx.schema)
  let flow := initializerFlow state (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) before.cells
  let p := TextKind.string.valueFirst file.prefixBytes state
  let origin : ReadEffects.Context := ⟨c, s.catalog, none⟩
  let native := NativeTextObjects.stringResult (readers file) file.prefixBytes state before.cells s.catalog
  have eq : native = StringReader.read origin g bodies flow p := by
    have integer : StringReader.integer origin g bodies flow = fun i => integerResult origin bodies flow (g.read i) := by
      funext i; rfl
    rw [StringReader.read, integer]
    exact stringResult (before := before) same allowed.1
  have fits : Compose.fits native.toExpressionResult maxSourceLength = true := allowed.2.2.2.2.1
  have nonempty : native.emptyValue = false := allowed.2.2.2.2.2.1
  have size : native.minimumLength = native.staticLength := allowed.2.2.2.2.2.2.1
  have positive := (of_decide_eq_true fits).1
  have present : p ≠ 0 := by
    intro zero
    apply positive
    change native.after = 0
    rw [eq, zero, StringReader.read]
    exact stringAtZero _ _ _
  have name := newNameAllowed_span _ _ _ _ _ allowed.1
  have earlier := TextKind.valueFirst_after .string bound name.2 present
  have bounded := TextKind.valueFirst_bound file.prefixBytes state .string
  rw [eq] at fits nonempty size
  obtain ⟨v, estimate, parsed, checked, fields, reads⟩ := StringReader.original (file := file) origin g bodies flow p rfl
    stored.texts.metadata stored.texts.count (textIntegerOriginal (s := s) original stored)
    (Nat.le_trans start (Nat.le_of_lt earlier)) bounded fits nonempty size
  have data := textGrammar_original bounded parsed
  have reached := (OperandReading.storedText stored layout v data.entries).symm.trans checked
  have read : NativeTextObjects.operand file state before ctx s .string (storedReaders file ctx s state before) = some ⟨v, estimate, textObjectReads file.prefixBytes state s.catalog v⟩ := by
    unfold NativeTextObjects.operand
    change ((textGrammar c g .string).read p).bind _ = _
    rw [parsed]
    simp [reached]
  rw [read]
  have storedFields := congrArg NativeObjects.stringFields ((congrArg NativeText.Result.toExpressionResult eq).trans fields)
  have storedReads := (congrArg NativeText.Result.reads eq).trans reads
  have installed := congr (congrArg NativeText.Result.mk storedFields) storedReads
  exact installed

noncomputable def objectReaders (file : OriginalFile) : NativeObjects.Readers :=
  CatalogOperands.readers file (readers file)

noncomputable abbrev mainProgram (p : MainWalk.Program) := MainPhysical.program (objectReaders p.file) p

/-- All primitive Main alternatives, including every rejected predecessor,
are determined by the physical readers on the reached cells and catalogue. -/
theorem mainOperands {p : MainWalk.Program} {s : MainWalk.Cursor} (valid : p.file.Valid)
    (stored : StoredPrefix p.file p.context s.parser s.facts) (same : CatalogOperands.Matched p.context (p.scope s) s.parser)
    (first : p.file.first ≤ s.parser.position) (bound : s.parser.position ≤ p.file.prefixBytes.length + 1) :
    MainPhysical.OperandInputs (objectReaders p.file) (mainProgram p) s := by
  apply CatalogOperands.observed valid stored rfl same first bound p.arguments (readers p.file) ((mainProgram p).textAccepted s)
  · have guard : ((mainProgram p).textAccepted s .character = true) =
        ((NativeTextObjects.character (readers p.file) p.file.prefixBytes s.parser s.facts.cells p.arguments (p.scope s).catalog).position ≠ 0) :=
      decide_eq_true_eq
    simp only [guard]
    exact characterInstallation valid stored rfl same first bound p.arguments
  · have guard : ((mainProgram p).textAccepted s .string = true) =
        ((NativeTextObjects.string (readers p.file) p.file.prefixBytes s.parser s.facts.cells p.arguments (p.scope s).catalog).position ≠ 0) :=
      decide_eq_true_eq
    simp only [guard]
    exact stringInstallation valid stored rfl same first bound p.arguments

end Silver.ScalarFunctions.Initializers.PhysicalText
