module

public import Silver.ScalarInitializerPhysicalArrayHeaders
public import Silver.ScalarInitializerNativeArrayReads

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PhysicalArrayHeaders
open Compose Occurrence

/-- The selected header and singleton choice read the same physical pool
as every aggregate component. Failure of either static bound rejects the
declaration for both Integer and Boolean arrays. -/
def objectWith (bound : Reader) (ri : NativeInteger.Reader) (rb : NativeArrayReads.ModelReader) (text : Source) (s : ParserState)
    (cells : ArrayBindings.InitializerCells.Storage) (arguments : Bool) (catalog : Visibility.Catalog) : NativeArrayObjects.State :=
  match staticParts (parts text s bound) with
  | none => NativeArrayObjects.invalid
  | some p => NativeArrayReads.object ri rb text s cells p arguments catalog (choice text p bound)

def object (ri : NativeInteger.Reader) (rb : NativeArrayReads.ModelReader) (text : Source) (s : ParserState)
    (cells : ArrayBindings.InitializerCells.Storage) (arguments : Bool) (catalog : Visibility.Catalog) : NativeArrayObjects.State :=
  objectWith (physical text s cells) ri rb text s cells arguments catalog

private theorem integer_static {text s arguments p} (ready : ArrayDeclarationReady text s arguments p) :
    p.lower.isStatic = true ∧ p.upper.isStatic = true := by
  obtain ⟨_, _, _, _, _, _, _, low, high, _⟩ := ready
  exact ⟨low, high⟩

private theorem boolean_static {text s arguments p} (ready : BooleanArrayDeclarationReady text s arguments p) :
    p.lower.isStatic = true ∧ p.upper.isStatic = true := by
  obtain ⟨_, _, _, _, _, _, _, low, high, _⟩ := ready
  exact ⟨low, high⟩

theorem objectWith_eq {reader : Reader} (ri : NativeInteger.Reader) (rb : NativeArrayReads.ModelReader) (t : Source) (s : ParserState)
    (cells : ArrayBindings.InitializerCells.Storage) (arguments : Bool) (catalog : Visibility.Catalog)
    (read : ReadsStatic t s reader) :
    objectWith reader ri rb t s cells arguments catalog = NativeArrayReads.object ri rb t s cells (arrayDeclarationParts t s) arguments catalog := by
  let p := arrayDeclarationParts t s
  have bounded : p.position ≤ t.length + 1 := NativeArrayReads.headerPosition_bound t s
  dsimp only [objectWith]
  rw [headers_of_read read]
  change (match staticParts p with | none => NativeArrayObjects.invalid | some h => NativeArrayReads.object ri rb t s cells h arguments catalog _) = _
  unfold staticParts
  by_cases fixed : (p.lower.isStatic && p.upper.isStatic) = true
  · rw [ite_eq_left fixed]
    exact congrArg (fun start => NativeArrayReads.object ri rb t s cells p arguments catalog start) (choices_of_read read p bounded)
  · rw [ite_eq_right fixed]
    change NativeArrayObjects.invalid = NativeArrayReads.object ri rb t s cells p arguments catalog
    unfold NativeArrayReads.object
    split
    · have rejected : ¬BooleanArrayDeclarationReady t s arguments p := fun h => fixed (Bool.and_eq_true_iff.mpr (boolean_static h))
      simp only [decide_eq_false rejected, NativeArrayObjects.declaration, Bool.false_eq_true, ↓reduceIte]
    · have rejected : ¬ArrayDeclarationReady t s arguments p := fun h => fixed (Bool.and_eq_true_iff.mpr (integer_static h))
      simp only [decide_eq_false rejected, NativeArrayObjects.declaration, Bool.false_eq_true, ↓reduceIte]

theorem object_eq (ri : NativeInteger.Reader) (rb : NativeArrayReads.ModelReader) (t : Source) (s : ParserState)
    (cells : ArrayBindings.InitializerCells.Storage) (arguments : Bool) (catalog : Visibility.Catalog)
    (count : s.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    object ri rb t s cells arguments catalog = NativeArrayReads.object ri rb t s cells (arrayDeclarationParts t s) arguments catalog :=
  objectWith_eq ri rb t s cells arguments catalog fun _ within => readStatic within count

end Silver.ScalarFunctions.Initializers.PhysicalArrayHeaders
