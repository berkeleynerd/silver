module

public import Silver.ScalarTextAssignment
public import Silver.ScalarCallReadEffectCalls

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
open Compose Predicate Initializers Packages ExpressionFunctions ReadEffects

def Form.footprint (layout : FrameLayout) (prior : Prefix) : Form → List ScalarProcedures.Cell
  | .whole | .character => []
  | .element i => Footprint.complete layout prior.reads (.integer i.term) i.parsed.value.entries

def Form.PackageShape : Form → Prop
  | .whole | .character => True
  | .element i => Locality.integerScalar i.term ∧
      ∀ entry ∈ i.parsed.value.entries, ∀ arg ∈ entry.written, Locality.actualScalar arg.2.value

def Payload.footprint (p : Payload) (layout : FrameLayout) (prior : Prefix) : List ScalarProcedures.Cell :=
  p.form.footprint layout prior ++ (Footprint.text layout prior.reads p.value.value.term.term ++
    Footprint.collect (p.value.value.entries.map (Footprint.arguments layout prior.reads)))

def Payload.PackageShape (p : Payload) : Prop :=
  p.form.PackageShape ∧ Locality.textScalar p.value.value.term.term ∧
    ∀ entry ∈ p.value.value.entries, ∀ arg ∈ entry.written, Locality.actualScalar arg.2.value

/-- A text write reads the original store and its calls' captured cells. An
element assignment additionally evaluates its own subscript in that store. -/
theorem Payload.evaluate_agrees (p : Payload) (ctx : ParseContext) (base : State) (layout : FrameLayout)
    {left right : SharedState} {prior : Prefix} {schema : StateSchema}
    (valid : prior.Valid schema) (leftFits : schema.Fits left.globals) (rightFits : schema.Fits right.globals)
    (shape : p.PackageShape) (same : SharedAgreement (p.footprint layout prior) left right) :
    p.evaluate ctx (prior.bodies right.globals) (Locality.state base layout right) =
      p.evaluate ctx (prior.bodies left.globals) (Locality.state base layout left) := by
  have covered : Locality.Included (p.form.footprint layout prior ++
      (Footprint.text layout prior.reads p.value.value.term.term ++
       Footprint.collect (p.value.value.entries.map (Footprint.arguments layout prior.reads)))) (p.footprint layout prior) :=
    fun _ member => member
  have bytes : p.bytes ctx (prior.bodies right.globals) (Locality.state base layout right) =
      p.bytes ctx (prior.bodies left.globals) (Locality.state base layout left) :=
    Locality.textBytes_agree same base layout prior.reads _ _
      (fun key included => Locality.prefix_evaluate_agrees same base layout (callerAt ctx) p.value.value.entries
        valid leftFits rightFits shape.2.2 covered.right.right key included)
      ((TextNames.ofBindings ctx.names).byteStore base.values) p.value.value.term.term shape.2.1 covered.right.left
  cases form : p.form with
  | whole | character => simpa only [Payload.evaluate, form] using bytes
  | element i =>
    have shaped := shape.1
    have reads := covered.left
    rw [form] at shaped reads
    have both := Locality.complete_agrees base layout (callerAt ctx) i.parsed.value.entries (.integer i.term)
      valid leftFits rightFits shaped.1 shaped.2 (same.mono reads)
    have index := (Option.map_inj_right (fun _ _ h => Value.integer.inj h)).mp both
    simp only [Payload.evaluate, form, index, bytes]
    rfl

end Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
