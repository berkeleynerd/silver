module

public import Silver.ScalarWorkerPackageGlobalValues

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ApplicationPackageDeclarations ApplicationPackageNames PackageObjectNative
open ApplicationPackageObjectRows
open ArrayBindings.InitializerCells

abbrev BooleanReader := Source → ParserState → Nat → Nat → Nat → Nat

/-- Local slots belong to the selected workers as well. The nonlocal call
uses its explicit mask and the independent no-functions condition wrapper. -/
def calls (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (backing : PackageCompletion.ObjectStorage) (flag : BooleanReader) : PackageObjectNative.Calls :=
  {PackageCompletion.objectCalls w reader backing with
    base := {(PackageCompletion.objectCalls w reader backing).base with
      scalar := fun text p names first after => (integer w text p names first after).toResult
      booleanInitializer := flag}}

def flag (w : PhysicalWorkers) (backing : PackageCompletion.ObjectStorage) : BooleanReader :=
  fun text state pos first after => (condition w text state (backing state).val pos first after).value.after

/-- The nonlocal Package_Object_At arm calls Boolean_Initializer with the
explicit No_Functions catalogue and consumes exactly its After field. The
physical initializer's remaining result fields, including all observations,
are deliberately discarded by this native caller. No empty-read assumption
is needed; the prior object read set is preserved for every returned value. -/
theorem booleanValue_full_initializer (w : PhysicalWorkers)
    (reader : BooleanElaboration.Native.Reader) (backing : PackageCompletion.ObjectStorage)
    (s : PackageObjectNative.Frame) (nonlocal : s.localObject = false) :
    PackageObjectNative.booleanValue (calls w reader backing (flag w backing)) s =
      ((condition w s.text s.result.object.frame (backing s.result.object.frame).val
        s.result.object.initFirst s.first s.last).value.after, s.result.reads) := by
  simp only [PackageObjectNative.booleanValue, PackageObjectNative.booleanFields,
    nonlocal, Bool.false_eq_true, ↓reduceIte]
  rfl

def originalFlag (file : OriginalFile) (cells : Storage) : BooleanReader :=
  fun text state pos first after =>
    (CatalogOperands.condition file text (initializationContext state first after) pos
      (booleanDeclarationFacts state) cells PackageNoCalls.noFunctions).1.after

def read (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (backing : PackageCompletion.ObjectStorage)
    (flag : BooleanReader) (text : Source) (frame : ParserState) (info : PackageBindings.Metadata) :
    PackageObjectNative.Result :=
  run (calls w reader backing flag) text frame info false PackageNoCalls.noFunctions

def modelBase (reader : BooleanElaboration.Native.Reader) (flag : BooleanReader) : ObjectCalls :=
  {modelObjectCalls reader with booleanInitializer := flag}

/-- The terminating semicolon bounds every global Object result even if a
raw input frame or an intermediate reader fails its caller's precondition. -/
theorem read_bound (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (storage : PackageCompletion.ObjectStorage) (admit : BooleanReader)
    (text : Source) (state : ParserState) (info : PackageBindings.Metadata) :
    (read w reader storage admit text state info).object.frame.position ≤ text.length + 1 :=
  PackageCompletion.object_cursor (calls := calls w reader storage admit) rfl
    text state info false PackageNoCalls.noFunctions

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
end
