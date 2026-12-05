module

public import Silver.ScalarControlOrdinaryEquations
public import Silver.ScalarCallReachedDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Compose Predicate ApplicationPackages

namespace BodyDeclarations

def replace {file} (s : ArrayWriteNative.Sources file) (bodies : Visibility.Catalog → Bodies) :
    ArrayWriteNative.Sources file := {s with bodies}

def Agree {file} (s : ArrayWriteNative.Sources file) (bodies : Visibility.Catalog → Bodies) :=
  ∀ catalog, SameDeclarations (s.bodies catalog) (bodies catalog)

private theorem integer {ctx catalog watch flow input a b} (same : SameDeclarations a b) :
    integerResult ⟨ctx, catalog, watch⟩ a flow input = integerResult ⟨ctx, catalog, watch⟩ b flow input := by
  cases input with
  | none => rfl
  | some v => simp only [integerResult, checkAt_declarations _ _ same]

attribute [local irreducible] NativeInput.callsAt reachedSource integerResult

private theorem array_ext {text} {a b : ArrayWriteNative.Readers text}
    (ints : a.integer = b.integer) (flags : a.condition = b.condition) : a = b := by
  cases a
  cases b
  cases ints
  cases flags
  rfl

private theorem scalar_ext {text} {a b : Assignments.Native.Readers text}
    (ints : a.integer = b.integer) (flags : a.boolean = b.boolean) : a = b := by
  cases a
  cases b
  cases ints
  cases flags
  rfl

theorem array {file s bodies} (same : Agree (file := file) s bodies) :
    s.readers = (replace s bodies).readers := by
  apply array_ext
  · funext ctx p facts catalog policy initials
    exact congrArg (fun (calls : NativeInput.Calls) => calls.integer p)
      (NativeInput.callsAt_declarations file ctx catalog policy facts _ _ (same catalog))
  · funext ctx p facts catalog
    exact congrArg (fun (calls : NativeInput.Calls) => calls.boolean p)
      (NativeInput.callsAt_declarations file ctx catalog NativeInput.ordinary facts _ _ (same catalog))

theorem procedure {file s bodies} (same : Agree (file := file) s bodies) :
    ProcedureCallNative.originalRead s = ProcedureCallNative.originalRead (replace s bodies) := by
  funext ctx p facts catalog formal policy initials
  exact congrArg (fun (calls : NativeInput.Calls) => NativeInput.implementation.eval calls formal p)
    (NativeInput.callsAt_declarations file ctx catalog policy facts _ _ (same catalog))

theorem scalar {file s bodies} (same : Agree (file := file) s bodies) :
    Assignments.Native.scalarReaders s = Assignments.Native.scalarReaders (replace s bodies) := by
  apply scalar_ext
  · funext ctx pos facts catalog
    dsimp only [Assignments.Native.scalarReaders, Assignments.Native.originalReaders, replace]
    rw [reachedSource_declarations file ctx catalog _ _ _ (same catalog)]
    exact integer (same catalog)
  · funext ctx pos facts catalog
    dsimp only [Assignments.Native.scalarReaders, Assignments.Native.originalReaders, replace]
    rw [reachedSource_declarations file ctx catalog _ _ _ (same catalog)]

theorem string {file ctx catalog policy facts model lengths a b} (same : SameDeclarations a b) :
    NativeText.ValueAtom.readInFlow file ctx catalog policy facts model a lengths =
      NativeText.ValueAtom.readInFlow file ctx catalog policy facts model b lengths := by
  have pieces : NativeText.ValueAtom.reached file ctx catalog policy facts model a lengths =
      NativeText.ValueAtom.reached file ctx catalog policy facts model b lengths := by
    funext p
    unfold NativeText.ValueAtom.reached
    rw [NativeInput.callsAt_declarations file ctx catalog policy facts model lengths same]
  funext p
  simp only [NativeText.ValueAtom.readInFlow, pieces]

theorem output {file a b lengths} (same : SameDeclarations a b) :
    OutputStatement.ordinaryReader file a lengths = OutputStatement.ordinaryReader file b lengths := by
  funext ctx pos facts catalog
  exact congrFun (string same) pos

theorem text {file ctx catalog facts a b lengths} (same : SameDeclarations a b) :
    TextAssignment.Native.ordinary file ctx catalog facts a lengths = TextAssignment.Native.ordinary file ctx catalog facts b lengths := by
  unfold TextAssignment.Native.ordinary
  dsimp only
  rw [reachedSource_declarations file ctx catalog _ _ lengths same, string same]
  have inputs : ∀ p, integerResult ⟨ctx, catalog, none⟩ a (ctx.flow facts)
          (((reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow b lengths).integer .allElements facts).read p) =
        integerResult ⟨ctx, catalog, none⟩ b (ctx.flow facts)
          (((reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow b lengths).integer .allElements facts).read p) :=
    fun _ => integer same
  rw [funext inputs]

theorem basic {file s bodies} (same : Agree (file := file) s bodies) (ctx catalog locals before) :
    (BasicStatement.Site.mk s ctx catalog locals before).read =
      (BasicStatement.Site.mk (replace s bodies) ctx catalog locals before).read := by
  let site : BasicStatement.Site file := ⟨s, ctx, catalog, locals, before⟩
  let other := {site with sources := replace s bodies}
  have attempt : site.attempt = other.attempt := by
    change ProcedureCallNative.attempt site.procedure _ = ProcedureCallNative.attempt site.procedure _
    rw [procedure same]
  have arms : site.arms = other.arms := by
    funext k
    cases k with
    | null | reject => rfl
    | output => exact congrArg (fun read => OutputStatement.arm .putLine file.prefixBytes ctx catalog read before) (output (same catalog))
    | put => exact congrArg (fun read => OutputStatement.arm .put file.prefixBytes ctx catalog read before) (output (same catalog))
    | arrayAssignment | booleanArrayAssignment => simp only [BasicStatement.Site.arms, site, other, array same]
    | scalarAssignment | booleanAssignment => simp only [BasicStatement.Site.arms, site, other, scalar same]
    | assignment =>
      change (match site.attempt with | some early => _ | none => _) = _
      rw [attempt]
      cases found : other.attempt with
      | some => simp only [BasicStatement.Site.arms, found]
      | none =>
        simp only [BasicStatement.Site.arms, found]
        exact congrArg (TextAssignment.Native.arm file.prefixBytes ctx before) (text (same catalog))
  change Basic.dispatchBody ctx catalog (Assignments.Native.scalarReaders s) before site.arms =
    Basic.dispatchBody ctx catalog (Assignments.Native.scalarReaders (replace s bodies)) before other.arms
  rw [arms, scalar same]

end BodyDeclarations
end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
