module

public import Silver.ApplicationScanReads
public import Silver.ScalarProcedureCallNativeRows

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open ApplicationPackages Predicate ScalarReadEffects

/-- Physical Checked_Actual has six components. The last is the complete
Read_Effect, including the state mask, both independent observation flags and
the direct-callee set. -/
structure ActualRecord where
  first : Nat := 0
  after : Nat := 0
  target : ProcedureActualResult := invalidProcedureActual
  object : WatchedObject := none
  state : Nat := 0
  reads : ReadEffect := noReads

def Actual.record (a : Actual) : ActualRecord :=
  ⟨a.first, a.after, a.target, a.object, a.state,
    ⟨a.reads, a.watchedObject, a.queriesValidity, a.directCallees⟩⟩

def ActualRecord.model (r : ActualRecord) : Actual :=
  ⟨r.first, r.after, r.target, r.object, r.state, r.reads.stateReads,
    r.reads.watchedObject, r.reads.queriesValidity, r.reads.directCallees⟩

theorem actual_records (a : Actual) (r : ActualRecord) :
    a.record.model = a ∧ r.model.record = r := ⟨rfl, rfl⟩

theorem default_actual_record : ({} : Actual).record = ({} : ActualRecord) := rfl

theorem expression_actual_record (s : Site) (read : ReadInput) (p : Nat) (f : ProcedureBindings.Formal) :
    let value := s.input read p f NativeInput.ordinary
    (PayloadArm.expression.eval s read p f).record =
      if value.after = 0 then {} else {first := p, after := value.after, reads := value.reads} := by
  by_cases missing : (s.input read p f NativeInput.ordinary).after = 0 <;>
    simp only [PayloadArm.eval, missing, ↓reduceIte] <;> rfl

theorem writable_actual_record (s : Site) (read : ReadInput) (p : Nat) (f : ProcedureBindings.Formal) :
    let target := s.target p f
    let object := watched s.ctx target
    let state := s.privateId object
    (PayloadArm.writable.eval s read p f).record =
      if object.isNone then {} else
        {first := p, after := target.after, target, object, state,
         reads := {noReads with stateReads := ownReads state f.mode}} := by
  by_cases missing : (watched s.ctx (s.target p f)).isNone = true <;>
    simp only [PayloadArm.eval, missing, ↓reduceIte] <;> rfl

/-- Procedure_Call installs the whole input read effect before checking
hidden writes or replaying siblings with the selected writable watch. -/
theorem installed_actual_reads (before : Frame) (row : Written) :
    (before.install row).result.readEffect = unionReads before.result.readEffect row.actual.record.reads := by
  simp only [Frame.install, ApplicationScan.readEffect, Actual.record, unionReads]

theorem sibling_record_guards (s : Site) (read : ReadInput) (w a : Actual) (f : ProcedureBindings.Formal) :
    siblingBody.eval s read w a f = true ↔
      (if a.record.object.isSome then w.record.object ≠ a.record.object
       else if w.record.state ≠ 0 then a.record.reads.stateReads.get w.record.state = false
       else let value := s.input read a.record.first f {NativeInput.ordinary with watch := w.record.object}
            a.record.after ≠ 0 ∧ value.after = a.record.after ∧ value.reads.watchedObject = false) :=
  sibling_guards s read w a f

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
