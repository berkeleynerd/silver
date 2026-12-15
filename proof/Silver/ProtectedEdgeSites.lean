module

public import Silver.ProtectedApplicationBasicSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open Compose Predicate PackageBindings ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ControlBlocks ProcedureCallNative

/-- All library procedure calls, including calls the wrapper handed off
to Basic_Body. A local procedure uses a different table. -/
def CallsProcedure (id : Nat) : Block → Prop
  | .empty => False
  | .basic _ rest => CallsProcedure id rest
  | .procedure call rest =>
    (match call with | .localCall _ _ => False | .libraryCall i _ _ => i = id) ∨ CallsProcedure id rest
  | .conditional _ yes no rest =>
    CallsProcedure id yes ∨ CallsProcedure id no ∨ CallsProcedure id rest
  | .iteration _ _ _ body rest => CallsProcedure id body ∨ CallsProcedure id rest

theorem CallsProcedure.present {id code} (site : CallsProcedure id code) : ¬ code.NoProcedures := by
  induction code with
  | empty => exact site.elim
  | basic _ _ ih => exact ih site
  | procedure => exact fun h => h
  | conditional _ _ _ _ yes no tail =>
    intro absent
    rcases site with left | right | later
    · exact yes left absent.1
    · exact no right absent.2.1
    · exact tail later absent.2.2
  | iteration _ _ _ _ _ body tail =>
    intro absent
    rcases site with inside | later
    · exact body inside absent.1
    · exact tail later absent.2

theorem calls_append (id : Nat) (head rest : Block) :
    CallsProcedure id (head.append rest) ↔ CallsProcedure id head ∨ CallsProcedure id rest := by
  induction head <;> simp_all only [Block.append, CallsProcedure, false_or, or_assoc]

/-- Only assignments whose outer call was selected by the protected
grammar are recorded as getters. Both alternative branches, every loop
body and every tail contribute to this list, without executing the code.
Every leaf uses the same source readers, including the length grammar,
flow model and function tables. The Boolean boundaries are projections
of the native leaf results. -/
inductive SiteTrace (file : OriginalFile) (readers : ArrayWriteNative.Sources file) : Visibility.Catalog → Bool → Block → Bool → List Nat → Prop
  | empty {catalog before} : SiteTrace file readers catalog before .empty before []
  | ordinary {site : BasicStatement.Site file} {item}
      (same : site.sources = readers)
      (fallback : ApplicationBasic.Fallthrough (ApplicationBasic.originalCalls site) (ApplicationBasic.frame site))
      (source : Statements.StepAt file site.ctx.model site.catalog site.text.static site.text.lengths
        site.before item site.read) :
      SiteTrace file readers site.catalog site.before.acquiresProtected (.basic item .empty)
        (ApplicationBasic.copyBody site.before site.read).acquiresProtected []
  | procedure {site : BasicStatement.Site file} {id payload}
      (same : site.sources = readers)
      (fallback : ApplicationBasic.Fallthrough (ApplicationBasic.originalCalls site) (ApplicationBasic.frame site))
      (source : ProcedureCall.Original site.sources site.procedure id payload site.read) :
      SiteTrace file readers site.catalog site.before.acquiresProtected
        (.procedure (ProcedureCall.originalStatement site.procedure payload id) .empty)
        (ApplicationBasic.copyBody site.before site.read).acquiresProtected []
  | getter {site : BasicStatement.Site file} {call id}
      (same : site.sources = readers)
      (source : ApplicationBasic.GetterReading site call) (selected : call.header.callee = .packageFunction id) :
      SiteTrace file readers site.catalog site.before.acquiresProtected (.basic (ApplicationBasic.getterStatement site call) .empty)
        (ApplicationBasic.getterResult site).acquiresProtected [id]
  | acquiring {site : BasicStatement.Site file} {layout id after trace}
      (same : site.sources = readers)
      (source : ApplicationBasic.ProcedureReading site layout id after trace) :
      SiteTrace file readers site.catalog site.before.acquiresProtected
        (.procedure (ApplicationBasic.procedureStatement site id after trace) .empty)
        (ApplicationBasic.procedureResult site id after).acquiresProtected []
  | append {catalog before middle after head rest xs ys}
      (first : SiteTrace file readers catalog before head middle xs)
      (second : SiteTrace file readers catalog middle rest after ys) :
      SiteTrace file readers catalog before (head.append rest) after (xs ++ ys)
  | conditional {catalog before middle after guard yes no xs ys}
      (left : SiteTrace file readers catalog before yes middle xs)
      (right : SiteTrace file readers catalog middle no after ys) :
      SiteTrace file readers catalog before (.conditional guard yes no .empty) after (xs ++ ys)
  | iteration {catalog before after inner index header body xs}
      (child : SiteTrace file readers catalog before body after xs) :
      SiteTrace file readers catalog before (.iteration inner index header body .empty) after xs

def Sites (file : OriginalFile) (readers : ArrayWriteNative.Sources file) (catalog : Visibility.Catalog) (before : Bool) (code : Block) (after : Bool) : Prop :=
  ∃ getters, SiteTrace file readers catalog before code after getters

theorem Sites.empty {file readers catalog before} : Sites file readers catalog before .empty before := ⟨_, .empty⟩

theorem Sites.append {file readers catalog before middle after head rest}
    (first : Sites file readers catalog before head middle) (second : Sites file readers catalog middle rest after) :
    Sites file readers catalog before (head.append rest) after := by
  obtain ⟨_, x⟩ := first
  obtain ⟨_, y⟩ := second
  exact ⟨_, .append x y⟩

theorem Sites.conditional {file readers catalog before middle after guard yes no}
    (left : Sites file readers catalog before yes middle) (right : Sites file readers catalog middle no after) :
    Sites file readers catalog before (.conditional guard yes no .empty) after := by
  obtain ⟨_, x⟩ := left
  obtain ⟨_, y⟩ := right
  exact ⟨_, .conditional x y⟩

theorem Sites.iteration {file readers catalog before after inner index header body}
    (child : Sites file readers catalog before body after) :
    Sites file readers catalog before (.iteration inner index header body .empty) after := by
  obtain ⟨_, x⟩ := child
  exact ⟨_, .iteration x⟩

theorem Sites.fallback {file} (site : BasicStatement.Site file) {code}
    (reason : ApplicationBasic.Fallthrough (ApplicationBasic.originalCalls site) (ApplicationBasic.frame site))
    (ready : site.text.Ready) (flow : site.sources.model [] site.ctx.model = site.ctx.model.flow)
    (arrays : site.ctx.model.ArraysReady file.prefixBytes) (positive : site.read.scan.position ≠ 0)
    (decoded : site.block = some code) :
    Sites file site.sources site.catalog site.before.acquiresProtected code
      (ApplicationBasic.copyBody site.before site.read).acquiresProtected := by
  rcases BasicStatement.source_block site ready flow arrays positive with
    ⟨item, step, found⟩ | ⟨id, payload, original, found⟩
  · cases Option.some.inj (decoded.symm.trans found)
    exact ⟨_, .ordinary rfl reason step⟩
  · cases Option.some.inj (decoded.symm.trans found)
    exact ⟨_, .procedure rfl reason original⟩

end Silver.Packages.ProtectedObjects.Locking
