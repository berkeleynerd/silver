module

public import Silver.ProtectedReportSitesStatements

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ReportSites
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers ControlBlocks

set_option maxRecDepth 4096

namespace Target
open ControlNative ProcedureCallNative

attribute [local irreducible] unionCallees ReadEffects.complete ProcedureCallNative.run

variable {x : Target}

private theorem guard_transfer {file ctx catalog bodies before tested yesAfter noInput noAfter result}
    {arm : Control.Arm}
    (guard : Control.Original file ctx catalog (fun f => ctx.flow f) bodies tested arm)
    (output : ConditionalOutput before tested arm.thenInput yesAfter noInput noAfter result) :
    x.Transfer (directFields before) (directFields arm.thenInput) (x.Condition arm) := by
  rw [← output.entry, guard.input]
  exact Transfer.read (directFields tested) (Control.effects ctx catalog arm.condition)
    (fun site => operand_read site ⟨ctx, catalog, none⟩)

private theorem loop_transfer {ctx catalog header before bodyInput bodyAfter result}
    (output : LoopOutput ctx catalog header before bodyInput bodyAfter result) :
    x.Transfer (directFields before) (directFields bodyInput) (x.Header header) := by
  rw [output.inputs]
  cases header with
  | counted index lower upper =>
    let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
    let read := fun v : CheckedInteger => ReadEffects.complete origin
      (.integer v.original.value.term) v.original.value.entries
    exact Transfer.pair (l := read lower) (r := read upper) (directFields before)
      (fun site => operand_read site origin) (fun site => operand_read site origin)
  | range | array => exact Transfer.same _ _

/-- The ordinary walk is used for closed Main locals. The walk's branch
observations are independent of whether the branch will be taken. -/
theorem ordinary_transfer {file catalog bodies layout ctx lengths before code after}
    (source : Walk file catalog bodies layout ctx lengths before code after) :
    x.Transfer (directFields before) (directFields after) (x.InBlock code) := by
  induction source with
  | empty => exact Transfer.same _ _
  | basic head _ tail => exact (basic_transfer head).sequence tail
  | procedure head _ tail => exact (procedure_transfer head).sequence tail
  | conditional guard _ _ _ _ _ output _ yes no tail =>
    rw [output.alternative] at no
    rw [output.final] at tail
    exact (guard_transfer guard output).sequence (yes.sequence (no.sequence tail))
  | iteration _ _ _ _ _ _ _ _ output _ body tail =>
    rw [output.final] at tail
    exact (loop_transfer output).sequence (body.sequence tail)

/-- Main and package routines use the full walk. Its wrapper-specific
getter and acquiring arms reuse the original operand and call transfers. -/
theorem full_transfer {file catalog bodies layout ctx lengths before code after}
    (source : Full.Walk file catalog bodies layout ctx lengths before code after) :
    x.Transfer (directFields before) (directFields after) (x.InBlock code) := by
  induction source with
  | empty => exact Transfer.same _ _
  | basic head _ tail => exact (basic_transfer head).sequence tail
  | procedure head _ tail => exact (procedure_transfer head).sequence tail
  | getter head _ _ _ tail => exact (getter_transfer head).sequence tail
  | @acquiring site physical id position lengths code after trace head _ _ _ _ tail =>
    exact (call_transfer head.context trace).sequence tail
  | conditional guard _ _ _ _ _ output _ yes no tail =>
    rw [output.alternative] at no
    rw [output.final] at tail
    exact (guard_transfer guard output).sequence (yes.sequence (no.sequence tail))
  | iteration _ _ _ _ _ _ _ _ output _ body tail =>
    rw [output.final] at tail
    exact (loop_transfer output).sequence (body.sequence tail)

theorem Recorded.runtime {s : ApplicationScan} {op : Names.Operation}
    (recorded : Recorded (.runtime op) (directFields s)) :
    s.completedEffects.directUses.get op = true := by
  rcases recorded with explicit | ⟨rfl, query⟩
  · cases op <;> first | exact explicit | exact Bool.or_eq_true_iff.mpr (.inl explicit)
  · exact Bool.or_eq_true_iff.mpr (.inr query)

theorem Recorded.callee {d : DirectFields} {id : Nat}
    (recorded : Recorded (.routine id) d) : Locking.HasCallee d.callees id :=
  recorded.resolve_left (fun h => h)

end Target
end Silver.Packages.ProtectedObjects.ReportSites
