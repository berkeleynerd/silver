module

public import Silver.ProtectedAliNativeTokens

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {u : Job} {m : Bool} {cs : Bytes} {d e : Data} {rows : List Line}

/-- Both LF and simultaneous EOF flush the pending word before ending the
line. Runs of LF between physical lines preserve the clean parser. -/
theorem run_lines {lines : List Bytes} (raw : Separated lf cs lines)
    (valid : ∀ c ∈ cs, octet c = true) (words : Lines lines rows)
    (allowed : ∀ row ∈ rows, supportedBytes row = true)
    (ok : Runs u m d rows e) :
    (cs.foldlM (byte u m) (clean (boundary d))).bind (finish u m) =
      some (clean (boundary e)) := by
  induction raw generalizing d rows with
  | empty =>
    cases words
    cases ok
    rfl
  | skip gap _ ih =>
    have lfChar := beq_iff_eq.mp gap
    cases lfChar
    rw [List.foldlM_cons, byte_lf]
    exact ih (fun _ h => valid _ (.tail _ h)) words allowed ok
  | last _ within =>
    cases words with
    | cons fields tail =>
      cases tail
      cases ok with
      | cons step done =>
        cases done
        exact physical_line fields valid within (allowed _ (.head _)) step
  | @next w c cs lines _ within gap _ ih =>
    have lfChar := beq_iff_eq.mp gap
    subst c
    cases words with
    | cons fields tail =>
      cases ok with
      | @cons _ next _ _ _ step rest =>
        have first := physical_line fields (fun _ h => valid _ (List.mem_append_left _ h)) within
          (allowed _ (.head _)) step
        have later := ih (fun _ h => valid _ (List.mem_append_right _ (.tail _ h))) tail
          (fun _ h => allowed _ (.tail _ h)) rest
        rw [List.foldlM_append]
        simp only [List.foldlM_cons, byte_lf, Option.bind_eq_bind]
        cases got : w.foldlM (byte u m) (clean (boundary d)) with
        | none => rw [got] at first; contradiction
        | some r =>
          rw [got, Option.bind_some] at first
          simp only [Option.bind_some, first]
          exact later

theorem run_layout {final phaseOne : Bytes} (same : final = phaseOne)
    (layout : Layout final rows) (ok : Runs u m d rows e) :
    readerLoop.run u m final phaseOne (clean (boundary d)) = some (clean (boundary e)) := by
  obtain ⟨physical, lines, words⟩ := layout.fields
  rw [← same, readerLoop_eq]
  exact run_lines lines layout.standard words layout.characters ok

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
