module

public import Silver.ScalarExpressionHelperSourceBridge
public import Silver.ScalarInitializerFlatWitness

@[expose] public section

namespace Silver.ScalarExpression.Native

/-- The default call site has No_Functions. This callback is unreachable there;
the physical interpreter itself retains an arbitrary callback on general frames. -/
def absentUserCall : OutputReader.FlatReader.UserCall := fun _ _ _ _ _ _ _ _ _ _ => fullInvalid

/-- Execute the current physical expression reader at the explicit native
defaults used by value-only callers. Singleton cells represent that caller's
ordinary initializer table; they do not restrict the physical helper domain. -/
def defaultRead (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) (arrays : ArrayBindings.Table)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (arrayReads : ArrayReadMode) : FullResult :=
  OutputReader.FlatReader.read absentUserCall
    (OutputReader.FlatReader.defaultFrame names maskFirst maskAfter arrays
      (ArrayBindings.InitializerCells.ofList (initials.map Integer.Interval.singleton)) elaborating)
    text position allowSign arrayReads

/-- The actual omitted reader arguments at value-only call sites. This is a
call-site specialization; the independent physical reader retains its full
interval-cell, flow, mask and callable domains. -/
def valueFrame (names : Environment) (maskFirst maskAfter : Nat) (arrays : ArrayBindings.Table)
    (initials : ArrayBindings.Initials) (elaborating : Bool) : OutputReader.FlatReader.Frame :=
  OutputReader.FlatReader.defaultFrame names maskFirst maskAfter arrays
    (ArrayBindings.InitializerCells.ofList (initials.map Integer.Interval.singleton)) elaborating

/-- Interpret each original declaration and use the native worker contracts.
No whole-reader equality or grammar correspondence is assumed here. -/
structure DefaultDeclarations (reader : OutputReader.FlatReader.Physical) (text : Source)
    (names : Environment) (maskFirst maskAfter : Nat) (arrays : ArrayBindings.Table)
    (initials : ArrayBindings.Initials) (elaborating : Bool) : Prop where
  bodies : ∀ mode, OutputReader.FlatReader.BodyEquations reader absentUserCall
    (valueFrame names maskFirst maskAfter arrays initials elaborating) text mode
  returns : ∀ mode, OutputReader.FlatReader.Returns reader
    (valueFrame names maskFirst maskAfter arrays initials elaborating) text mode
  workers : ∀ mode, OutputReader.TailContracts.Refines (reader.readers mode) (reader.groups mode)
    (valueFrame names maskFirst maskAfter arrays initials elaborating) text

structure PhysicalEquations (calls : Calls) (reader : OutputReader.FlatReader.Physical) : Prop where
  declarations : ∀ text, ValidText text → ∀ names maskFirst maskAfter arrays initials elaborating,
    ValidEnvironment text names → ValidMask text maskFirst maskAfter →
    ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials →
    DefaultDeclarations reader text names maskFirst maskAfter arrays initials elaborating
  expression : ∀ text, ValidText text → ∀ position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads,
    position ≤ text.length + 1 → ValidEnvironment text names → ValidMask text maskFirst maskAfter →
    ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials →
    calls.readExpression text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      (reader.expressionAt (valueFrame names maskFirst maskAfter arrays initials elaborating)
        text position allowSign arrayReads).toResult

/-- The public value callback is the projection of the current physical tree,
not the obsolete scalar-package atom/group dispatch. Every argument allowed by
this call site's declared domain remains quantified, including rejected inputs. -/
structure Equations (calls : Calls) : Prop extends HelperEquations calls where
  physical : ∃ reader, PhysicalEquations calls reader
  arrayAttribute : ∀ text, ValidText text → ∀ position names arrays maskFirst maskAfter rangeQuery,
    position ≤ text.length + 1 → ValidEnvironment text names → ValidMask text maskFirst maskAfter →
    ArrayBindings.ValidTable text arrays →
    calls.readArrayAttribute text position names arrays maskFirst maskAfter rangeQuery =
      (fullArrayAttributeBody.eval calls
        ({text, position, names, arrays, maskFirst, maskAfter, rangeQuery} : Context).locals).toResult

instance (calls : Calls) : Coe (Equations calls) (HelperEquations calls) := ⟨Equations.toHelperEquations⟩

theorem defaultRead_table (text : Source) (valid : ValidText text)
    (position : Nat) (names : Environment) (maskFirst maskAfter : Nat) (allowSign : Bool)
    (arrays : ArrayBindings.Table) (initials : ArrayBindings.Initials) (elaborating : Bool) (arrayReads : ArrayReadMode)
    (bound : position ≤ text.length + 1) (environment : ValidEnvironment text names)
    (mask : ValidMask text maskFirst maskAfter) (metadata : ArrayBindings.ValidTable text arrays)
    (values : ArrayBindings.ValidInitials initials) :
    defaultRead text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      ⟨ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads,
        ScalarReadEffects.noReads⟩ :=
  OutputReader.FlatReader.default_table absentUserCall valid environment mask metadata values elaborating allowSign arrayReads bound

theorem interpreted_readExpression_table (calls : Calls) (_primitives : Primitives calls) (equations : Equations calls)
    (text : Source) (valid : ValidText text) (position : Nat) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (arrays : ArrayBindings.Table) (initials : ArrayBindings.Initials) (elaborating : Bool) (arrayReads : ArrayReadMode)
    (bound : position ≤ text.length + 1) (environment : ValidEnvironment text names)
    (mask : ValidMask text maskFirst maskAfter) (metadata : ArrayBindings.ValidTable text arrays)
    (values : ArrayBindings.ValidInitials initials) :
    calls.readExpression text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads := by
  obtain ⟨reader, equations⟩ := equations.physical
  have declarations := equations.declarations text valid names maskFirst maskAfter arrays initials elaborating
    environment mask metadata values
  have users : OutputReader.FlatReader.UserCursor absentUserCall
      (valueFrame names maskFirst maskAfter arrays initials elaborating) text := by
    intro allowed
    exact False.elim (allowed rfl)
  have physical := OutputReader.FlatReader.physical_read reader absentUserCall valid metadata users
    declarations.bodies declarations.returns declarations.workers bound allowSign arrayReads
  rw [equations.expression text valid position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads
    bound environment mask metadata values, physical]
  change (defaultRead text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads).toResult = _
  rw [defaultRead_table text valid position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads
    bound environment mask metadata values]

theorem interpreted_readExpression (calls : Calls) (primitives : Primitives calls) (equations : Equations calls)
    (text : Source) (valid : ValidText text) (position : Nat) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (bound : position ≤ text.length + 1) (environment : ValidEnvironment text names)
    (mask : ValidMask text maskFirst maskAfter) :
    calls.readExpression text position names maskFirst maskAfter allowSign =
      read text position names maskFirst maskAfter allowSign := by
  rw [interpreted_readExpression_table calls primitives equations text valid position names maskFirst maskAfter
    allowSign {} [] false .allElements bound environment mask
    (by simp [ArrayBindings.ValidTable, ArrayBindings.ValidTypes, ArrayBindings.maxBindings, ArrayBindings.maxTypes])
    (by simp [ArrayBindings.ValidInitials, ArrayBindings.maxElements])]
  exact table_read_empty text position names maskFirst maskAfter allowSign [] false .allElements

theorem interpreted_arrayAttribute (calls : Calls) (primitives : Primitives calls) (equations : Equations calls)
    (text : Source) (valid : ValidText text) (position : Nat) (names : Environment)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (rangeQuery : Bool)
    (bound : position ≤ text.length + 1) (environment : ValidEnvironment text names)
    (mask : ValidMask text maskFirst maskAfter) (metadata : ArrayBindings.ValidTable text arrays) :
    calls.readArrayAttribute text position names arrays maskFirst maskAfter rangeQuery =
      ArrayAttributes.read text position names arrays maskFirst maskAfter rangeQuery := by
  rw [equations.arrayAttribute text valid position names arrays maskFirst maskAfter rangeQuery bound environment mask metadata,
    fullArrayAttribute_denotation]
  change arrayAttributeEquation calls text position names arrays maskFirst maskAfter rangeQuery = _
  exact arrayAttribute_equation calls primitives equations text valid position names arrays maskFirst maskAfter rangeQuery
    bound environment mask metadata

/-- The new interface has a constructed witness: the physical interpreter's
complete result projection is proved, not postulated as semantic equality. -/
theorem model_equations : Equations modelCalls where
  toHelperEquations := model_helper_equations
  physical := by
    refine ⟨OutputReader.FlatReader.canonical absentUserCall, ?_, ?_⟩
    · intro text valid names maskFirst maskAfter arrays initials elaborating environment mask metadata values
      have domain := OutputReader.FlatReader.defaultFrame_domain valid environment mask metadata values elaborating
      have witness := OutputReader.FlatReader.default_witness absentUserCall domain rfl
      exact ⟨witness.1, witness.2.1, witness.2.2⟩
    · intro text valid position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads
        bound environment mask metadata values
      change ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads =
        (defaultRead text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads).toResult
      rw [defaultRead_table text valid position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads
        bound environment mask metadata values]
  arrayAttribute := by
    intro text _ position names arrays maskFirst maskAfter rangeQuery _ _ _ _
    rw [fullArrayAttribute_denotation]
    change ArrayAttributes.read text position names arrays maskFirst maskAfter rangeQuery =
      arrayAttributeEquation modelCalls text position names arrays maskFirst maskAfter rangeQuery
    exact (arrayAttribute_model_equation ..).symm

end Silver.ScalarExpression.Native
