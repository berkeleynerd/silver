module

public import Silver.ScalarInitializerPackageObjectFrames

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageDeclarations PackageStored

/-- The successful declaration prefix supplies the stored reader invariant
at the actual hidden frame. It does not assume initializer acceptance. -/
theorem local_stored {bound before ctx} {calls : Calls} {s named typed : Frame}
    (stored : Stored bound s.info ctx (initializationContext s.original 0 0) before)
    (hide : calls.base.hideOuter = ApplicationPackageFrames.hideOuter)
    (localObject : s.localObject = true)
    (first : nameStep calls s = some named) (second : typeStep calls named = some typed) :
    Stored bound s.info ctx
      (initializationContext typed.result.object.frame typed.first typed.last) before := by
  have hidden := name_local_frame localObject first
  have frame := (type_frame second).trans hidden.2.2.1
  have nfirst := congrArg Frame.first (name_header first)
  have nlast := congrArg Frame.last (name_header first)
  have tfirst := congrArg Frame.first (type_header second)
  have tlast := congrArg Frame.last (type_header second)
  change named.first = s.first at nfirst
  change named.last = s.last at nlast
  change typed.first = named.first at tfirst
  change typed.last = named.last at tlast
  have firstName := tfirst.trans nfirst
  have lastName := tlast.trans nlast
  rw [hide] at frame hidden
  rw [frame, firstName, lastName]
  have live := hidden.2.2.2
  rw [hidden.2.2.1] at live
  exact stored_hidden stored ⟨s.first, s.last⟩ live

/-- Header cursors and the initializer window of a successful local object
come from its original name/type prefix. In particular, the self mask has a
positive nonempty span before either scalar callback is interpreted. -/
theorem local_window {calls : Calls} {text original info catalog named typed}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (first : nameStep calls (initial calls text original info true catalog) = some named)
    (second : typeStep calls named = some typed) :
    0 < typed.first ∧ typed.first < typed.last ∧
      typed.last < typed.result.object.initFirst ∧
      typed.result.object.initFirst ≤ text.length + 1 := by
  have hidden := name_local_frame rfl first
  have head := name_header first
  have tail := type_header second
  have ntext := congrArg Frame.text head
  have nfirst := congrArg Frame.first head
  have nlast := congrArg Frame.last head
  have ncolon := congrArg Frame.colonEnd head
  have nconstant := congrArg Frame.constantEnd head
  have tfirst := congrArg Frame.first tail
  have tlast := congrArg Frame.last tail
  change typed.first = named.first at tfirst
  change typed.last = named.last at tlast
  change named.text = text at ntext
  change named.first = calls.base.skip text original.position at nfirst
  change named.last = calls.base.nameAfter text (calls.base.skip text original.position) at nlast
  change named.colonEnd = calls.base.take text (calls.base.nameAfter text (calls.base.skip text original.position)) (.symbol ":") at ncolon
  change named.constantEnd = calls.base.take text (calls.base.take text (calls.base.nameAfter text (calls.base.skip text original.position)) (.symbol ":")) (.word "constant") at nconstant
  have namedValid : PackageBindings.validName (ApplicationPackageNames.metadataText text) ⟨named.first, named.last⟩ = true := by
    simpa only [initial, nfirst, nlast, base, modelObjectCalls] using hidden.1
  have colon : named.colonEnd ≠ 0 := by
    rw [ncolon]
    exact hidden.2.1
  have ctoken : named.colonEnd = fixedAfter named.text named.last ":" false := by
    rw [ncolon, ntext, nlast, base]
    rfl
  have constant : named.constantEnd = fixedAfter named.text named.colonEnd "constant" true := by
    rw [nconstant, ntext, ncolon, base]
    rfl
  have window := type_window reader base ctoken constant colon second
  rw [ntext] at window
  rw [tfirst, tlast]
  have span := (ApplicationPackageNames.Native.validName_domain namedValid).2
  exact ⟨span.1, span.2.1, window⟩

/-- Complete native success exposes the actual local prefix and its stored
facts. The enclosing declaration walk can use the returned stages directly;
it supplies neither a successful semantic initializer nor a hidden frame. -/
theorem source_local_prefix {bound before ctx} {calls : Calls} {text original info catalog}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (stored : Stored bound info ctx (initializationContext original 0 0) before)
    (accepted : (run calls text original info true catalog).object.frame.position ≠ 0) :
    ∃ named typed value,
      nameStep calls (initial calls text original info true catalog) = some named ∧
      typeStep calls named = some typed ∧
      (if typed.result.object.mark.kind = .integer then scalarStep calls typed else booleanStep calls typed) = some value ∧
      finish calls value = run calls text original info true catalog ∧
      Stored bound info ctx (initializationContext typed.result.object.frame typed.first typed.last) before ∧
      0 < typed.first ∧ typed.first < typed.last ∧
      typed.last < typed.result.object.initFirst ∧
      typed.result.object.initFirst ≤ text.length + 1 := by
  obtain ⟨named, typed, value, first, second, last, done, _⟩ := source accepted
  have hide : calls.base.hideOuter = ApplicationPackageFrames.hideOuter := by rw [base]; rfl
  have retained := local_stored (s := initial calls text original info true catalog)
    stored hide rfl first second
  exact ⟨named, typed, value, first, second, last, done, retained,
    local_window reader base first second⟩

end Silver.ScalarFunctions.Initializers.PackageObjectNative
