module

public import Silver.ScalarInitializerFlatCellBounds
public import Silver.ScalarInitializerArrayObjectSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ArrayObjectSource
open Compose ScalarExpression ScalarExpression.Native ScalarExpression.Native.OutputReader
open OutputReader.FlatReader ArrayBindings.InitializerCells PhysicalArrayHeaders

/-- The two anonymous bounds and the singleton choice pass the same physical
initialization cells, with elaboration enabled and every other trailing
argument left at the Integer reader's declared default. -/
def boundFrame (state : ParserState) (cells : Storage) :=
  defaultFrame state.scalarNames 0 0 state.arrayNames.table cells true

def boundReader (reader : Physical) (text : Source) (state : ParserState) (cells : Storage) : PhysicalArrayHeaders.Reader := fun p =>
  (reader.expressionAt (boundFrame state cells) text p true .allElements).toResult

private theorem zeroMask (text : Source) : ValidMask text 0 0 := .inl ⟨rfl, rfl⟩

theorem canonical_bounds (user : UserCall) {text : Source} {state : ParserState} (cells : Storage)
    (source : Native.ValidText text) (valid : Expressions.ValidState text state) :
    ReadsStatic text state (boundReader (canonical user) text state cells) := by
  intro p within
  exact read_static_table user source valid.2.2.2.2.2.1 (zeroMask text) valid.arrays.1 cells
    valid.arrays.2.2.1 true true .allElements within

/-- This uses the original atom, group and operator bodies, the machine
return domains and the two native loop refinements at the actual call frame.
It applies to any implementation of those declarations. -/
theorem original_bounds (reader : Physical) (user : UserCall) {text : Source} {state : ParserState} (cells : Storage)
    (source : Native.ValidText text) (valid : Expressions.ValidState text state) :
    let f := boundFrame state cells
    (∀ m, BodyEquations reader user f text m) → (∀ m, Returns reader f text m) →
    (∀ m, TailContracts.Refines (reader.readers m) (reader.groups m) f text) →
    ReadsStatic text state (boundReader reader text state cells) := by
  intro f bodies returns workers p within
  exact physical_static_table reader user source valid.2.2.2.2.2.1 (zeroMask text) valid.arrays.1 cells
    valid.arrays.2.2.1 true true .allElements within bodies returns workers

/-- Both complete source-selected declaration bodies use the same physical
header and association index. All aggregate components retain their actual
initialization pool and catalogue. Rejection returns the physical invalid
state, including when a nonstatic subscript fails to advance. -/
theorem Checked.bound_calls {tokens} (checked : Checked tokens) (reader : Physical) (user : UserCall)
    (ri : NativeInteger.Reader) (rb : NativeArrayReads.ModelReader) {text : Source} {state : ParserState}
    (cells : Storage) (arguments : Bool) (catalog : Visibility.Catalog) (source : Native.ValidText text)
    (valid : Expressions.ValidState text state) :
    let f := boundFrame state cells
    (∀ m, BodyEquations reader user f text m) → (∀ m, Returns reader f text m) →
    (∀ m, TailContracts.Refines (reader.readers m) (reader.groups m) f text) →
    SourceBridge.expressionDeclaration "array_declaration_model" tokens = some (model, []) ∧
    BooleanDeclarationNative.SourceChecks.ordinaryFunction "array_declaration_at" tokens = some executable ∧
    objectWith (boundReader reader text state cells) ri rb text state cells arguments catalog =
      PhysicalArrayHeaders.object ri rb text state cells arguments catalog := by
  intro f bodies returns workers
  have observed := original_bounds reader user cells source valid bodies returns workers
  have named : ValidEnvironment text state.scalarNames := valid.2.2.2.2.2.1
  exact ⟨checked.modelBody, checked.executableBody,
    (objectWith_eq ri rb text state cells arguments catalog observed).trans (object_eq ri rb text state cells arguments catalog named.1).symm⟩

end Silver.ScalarFunctions.Initializers.ArrayObjectSource
