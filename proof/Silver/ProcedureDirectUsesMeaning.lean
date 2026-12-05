module

public import Silver.ProcedureDirectUsesNative
public import Silver.ProcedureBindingsSourceBridge

@[expose] public section

namespace Silver.Predicate.ProcedureDirectUsesNative
open Compose

/-- The full source function domains retain the native metadata representation.
Read_Form's equality is its checked Static contract, whose native discharge is
required separately. Unit_Uses is imported through its own source bridge. -/
structure LinkedSource (calls : Calls) (bindings : ProcedureBindings.Native.Calls) : Prop where
  definitions : Equations calls
  unitUses : calls.unitUses = bindings.unitUses
  readForm : calls.form .executable = calls.form .model
  typed : ∀ reader text form, ProcedureBindings.Native.MetadataType (calls.form reader text form).state.procedures

theorem selected_interpreted (calls : Calls) (bindings : ProcedureBindings.Native.Calls)
    (source : ProcedureBindings.SourceBridge.InterpretedSource bindings) (linked : LinkedSource calls bindings)
    (state : Compose.ParserState) (includeLocal : Bool) (typed : ProcedureBindings.Native.MetadataType state.procedures) :
    calls.selected state includeLocal = selectedUses state includeLocal := by
  rw [linked.definitions.selected state includeLocal typed]
  apply selected_denotation
  rw [linked.unitUses]
  exact (ProcedureBindings.SourceBridge.interpreted_complete bindings source).unitUses _ _ typed

theorem model_interpreted (calls : Calls) (bindings : ProcedureBindings.Native.Calls)
    (source : ProcedureBindings.SourceBridge.InterpretedSource bindings) (linked : LinkedSource calls bindings)
    (text : Source) (includeLocal : Bool) :
    calls.model text includeLocal = select (calls.form .model) text includeLocal := by
  rw [linked.definitions.model]
  exact model_denotation calls text includeLocal fun form =>
    selected_interpreted calls bindings source linked _ includeLocal (linked.typed .model text form)

theorem executable_interpreted (calls : Calls) (bindings : ProcedureBindings.Native.Calls)
    (source : ProcedureBindings.SourceBridge.InterpretedSource bindings) (linked : LinkedSource calls bindings)
    (text : Source) (includeLocal : Bool) :
    calls.executable text includeLocal = select (calls.form .model) text includeLocal := by
  rw [linked.definitions.executable,
    executable_denotation calls text includeLocal (fun form =>
      selected_interpreted calls bindings source linked _ includeLocal (linked.typed .executable text form)),
    linked.readForm]


/-- A concrete interpretation for any native-typed form reader. The new
selector equations do not require an arbitrary effect table or summary. -/
def modelCalls (read : Source → Form → ScanResult) : Calls where
  form _ := read
  unitUses := ProcedureBindings.unitUses
  selected := selectedUses
  model := select read
  executable := select read

theorem model_equations (read : Source → Form → ScanResult) : Equations (modelCalls read) where
  selected state includeLocal _ := (selected_denotation (modelCalls read) state includeLocal rfl).symm
  model text includeLocal := (model_denotation (modelCalls read) text includeLocal (fun _ => rfl)).symm
  executable text includeLocal := (executable_denotation (modelCalls read) text includeLocal (fun _ => rfl)).symm

theorem model_linked (read : Source → Form → ScanResult)
    (typed : ∀ text form, ProcedureBindings.Native.MetadataType (read text form).state.procedures) :
    LinkedSource (modelCalls read) ProcedureBindings.Native.modelCalls where
  definitions := model_equations read
  unitUses := rfl
  readForm := rfl
  typed _ := typed

end Silver.Predicate.ProcedureDirectUsesNative
