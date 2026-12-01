module

public import Silver.ScalarOutputBasicDispatch

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Rejection
open Compose Predicate ApplicationPackages

def raw (text : Source) (ctx : ParseContext) (before : ApplicationScan) : ApplicationScan :=
  {before with scan := {before.scan with
    position := callAfter text ctx.names before.scan.position .reject ctx.scalarNames ctx.arrayTable
      (ctx.subtypeHiding.get .reject) ctx.booleanNames ctx.contextFirst ctx.packageFirst ctx.packageAfter
    facts := {before.scan.facts with path := before.scan.facts.path.reject}}}

structure At (file : OriginalFile) (ctx : ParseContext) (before after : ApplicationScan) : Prop where
  present : before.scan.position ≠ 0
  selected : basicKind file.prefixBytes ctx before.scan = .reject
  progress : before.scan.position < (bodyToken file.prefixBytes (raw file.prefixBytes ctx before).scan (.symbol ";")).position
  result : after = Basic.finish file.prefixBytes before (raw file.prefixBytes ctx before)

theorem At.arguments {file ctx before after} (source : At file ctx before after) : ctx.hasArguments = true := by
  have selected := source.selected
  cases arguments : ctx.hasArguments with
  | true => rfl
  | false =>
    simp only [basicKind, arguments, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at selected
    repeat' (first | contradiction | split at selected)

theorem At.flow {file ctx before after} (source : At file ctx before after) :
    ctx.flow after.scan.facts = {ctx.flow before.scan.facts with path := (ctx.flow before.scan.facts).path.reject} := by
  rw [source.result]
  unfold Basic.finish
  dsimp only
  rw [ite_eq_right (Nat.not_le.mpr source.progress)]
  change ctx.flow {before.scan.facts with path := before.scan.facts.path.reject} = _
  rw [ParseContext.flow_withPath]
  rfl

def arms (text : Source) (ctx : ParseContext) (before : ApplicationScan)
    (other : BasicKind → Basic.Outcome) : BasicKind → Basic.Outcome
  | .reject => .ordinary (raw text ctx before)
  | kind => other kind

theorem of_dispatch {file : OriginalFile} {ctx : Predicate.Native.Context} {catalog before other}
    {readers : Assignments.Native.Readers file.prefixBytes}
    (present : before.scan.position ≠ 0) (selected : basicKind file.prefixBytes ctx.model before.scan = .reject)
    (accepted : (Basic.dispatchBody ctx catalog readers before (arms file.prefixBytes ctx.model before other)).scan.position ≠ 0) :
    At file ctx.model before (Basic.dispatchBody ctx catalog readers before (arms file.prefixBytes ctx.model before other)) := by
  have equation : Basic.dispatchBody ctx catalog readers before (arms file.prefixBytes ctx.model before other) =
      Basic.finish file.prefixBytes before (raw file.prefixBytes ctx.model before) := by
    simp only [Basic.dispatchBody, present, ↓reduceIte, Basic.selected_kind, selected, arms]
  have positive := equation ▸ accepted
  unfold Basic.finish at positive
  dsimp only at positive
  split at positive
  · exact False.elim (positive rfl)
  · rename_i advanced
    exact ⟨present, selected, Nat.lt_of_not_ge advanced, equation⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Rejection
