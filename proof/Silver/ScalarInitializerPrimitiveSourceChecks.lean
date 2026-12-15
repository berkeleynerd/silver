module

public import Silver.OutputBodyCertificate
public import Silver.NamesOperationSetSource
public import Silver.ScalarInitializerNativeInteger
public import Silver.ScalarInitializerNativeBoolean
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Initializers

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace NativeInteger

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem Frame.install_operations (f : Frame) (op : Names.Operation) :
    f.install.directUses.get op =
      (f.state.directUses.get op || (decide (op = .validity) && f.value.effects.queriesValidity)) :=
  (Names.OperationSetSource.pointwise {} {} f.state.directUses f.value.effects.queriesValidity op).2

theorem Frame.validity_controls (f : Frame) :
    ({f with value := {f.value with effects := {f.value.effects with queriesValidity := false}}} : Frame).install.directUses.validity =
        f.state.directUses.validity ∧
      ({f with value := {f.value with effects := {f.value.effects with queriesValidity := true}}} : Frame).install.directUses.validity = true := by
  simp [Frame.install, Names.OperationSet.withValidityQuery, Names.OperationSet.set,
    Names.OperationSet.ofFunction]

end NativeInteger

namespace NativeBoolean
open Compose

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem finish_operations (text : Source) (state : ParserState) (arguments : Bool) (after : Nat)
    (ready : booleanDeclarationReady text state arguments (booleanDeclarationParts text state) = true)
    (advanced : state.position < fixedAfter text after ";" false) (queried : Bool) (callees : PackageBindings.RoutineSet) (op : Names.Operation) :
    (finish text state arguments (after, ⟨queried, callees⟩)).directUses.get op =
      (state.directUses.get op || (decide (op = .validity) && queried)) := by
  have pointwise := (Names.OperationSetSource.pointwise {} {} state.directUses queried op).2
  rw [(Names.OperationSetSource.meanings {} {} state.directUses queried).2.1] at pointwise
  simpa only [finish, ready, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ite_eq_right (Nat.not_le_of_gt advanced)] using pointwise

theorem validity_controls (text : Source) (state : ParserState) (arguments : Bool) (after : Nat)
    (ready : booleanDeclarationReady text state arguments (booleanDeclarationParts text state) = true)
    (advanced : state.position < fixedAfter text after ";" false) :
    (finish text state arguments (after, ⟨false, PackageBindings.emptyRoutineSet⟩)).directUses.validity = state.directUses.validity ∧
      (finish text state arguments (after, ⟨true, PackageBindings.emptyRoutineSet⟩)).directUses.validity = true := by
  constructor
  · simpa only [Names.OperationSet.get, decide_true, Bool.true_and, Bool.or_false] using
      finish_operations text state arguments after ready advanced false PackageBindings.emptyRoutineSet .validity
  · simpa only [Names.OperationSet.get, decide_true, Bool.true_and, Bool.or_true] using
      finish_operations text state arguments after ready advanced true PackageBindings.emptyRoutineSet .validity

end NativeBoolean
end Silver.ScalarFunctions.Initializers
