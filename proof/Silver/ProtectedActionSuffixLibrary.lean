module

public import Silver.ProtectedActionCurrentLibrary
public import Silver.ProtectedOrdinaryStatePrefix

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Packages PackageBindings

theorem PrefixFacts.protected_footer {info : Metadata} {p : Prefix} {library : RoutineLibrary}
    (prior : PrefixFacts info p library) (name : NameSpan) :
    PrefixFacts {info with protectedBodyEnd := name} p library :=
  ⟨prior.valid, prior.length, prior.reads, prior.slots, prior.members, prior.typed,
    prior.localOn, prior.agrees, prior.validProcedures, prior.procedureSlots⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages Packages.ProtectedObjects ActionRuntime

/-- The exact protected body selects a checked callable library, including
its footer metadata. All executable procedure entries retain their matching
effect rows, and no completed library is assumed as an input. -/
theorem ParsedPackage.action_body_library {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result out}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (valid : sources.Valid)
    (body : BodyFrame.BodyRead
      (Completion.step (MainPhysical.expression (.packed sources .packageBody))
        (PackageReaders.completionCalls (.packed sources .packageBody) length reader cells base))
      (sources.prefix .packageBody) parsed.actionOuter.globals parsed.actionOuter.info out) :
    ∃ p library, PrefixFacts out.info p library ∧ p.locals = [] ∧ library.EntriesLinked := by
  obtain ⟨saved, inner, rows, ended, entry, history, live, _, _, _, metadata, _, _⟩ := body.source
  obtain ⟨specified, p, library, installed, facts, noLocals⟩ :=
    parsed.action_library valid entry history live
  have linked := installed.entriesLinked RoutineLibrary.empty_entriesLinked rfl
  rw [metadata]
  exact ⟨p, library, facts.protected_footer _, noLocals, linked⟩

end Silver.ApplicationAdmission.Current
