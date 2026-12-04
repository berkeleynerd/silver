module

public import Silver.ScalarInitializerPackedContext

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ExpressionFunctions

variable (r : PackedReaders) {file : OriginalFile} (s : Site file) (actual : InvocationFacts s)
    (declared : SameDeclarations (CatalogDeclarations.lookup s.catalog s.context.model.arrayTypes) s.bodies)

include actual declared
attribute [local irreducible] NativeInput.callsAt reachedSource selectedBodies

/-- The integer branch of Package_Object_At calls Integer_Initializer on its
actual frame, including the declared name mask and initial scalar flow. -/
theorem packed_object_integer (state : ParserState) (first after p : Nat)
    (ctx : s.context.model = initializationContext state first after)
    (policy : s.policy = {mask := ⟨s.context.model.maskFirst, s.context.model.maskAfter⟩})
    (model : s.model = fun f => ArrayBindings.InitializerCells.flow s.context.model f s.cells)
    (start : file.first ≤ p)
    (legal : s.inputs.outputDomain p (booleanDeclarationFacts state) (booleanDeclarationFacts state).count) :
    r.physical.integerAt s.inputs (booleanDeclarationFacts state) p =
      (PackagePhysical.calls file r.static.condition s.cells).integer file.prefixBytes state p first after s.catalog := by
  have selected := (packed_catalogue_operands r s actual declared p (booleanDeclarationFacts state) _ start legal).1
  change _ = (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes)
    (initializationContext state first after) s.catalog
    ⟨(initializationContext state first after).maskFirst, (initializationContext state first after).maskAfter⟩
    (booleanDeclarationFacts state) s.cells).integer p
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, ← ctx]
  simpa only [CatalogOperands.calls, Site.lengths, policy, model] using selected

/-- Boolean package initializers keep their declared name in the context and
supply an empty call mask. Read_Condition_Into returns both fields consumed
by the actual object reader. -/
theorem packed_object_boolean (state : ParserState) (first after p : Nat)
    (ctx : s.context.model = initializationContext state first after) (policy : s.policy = {mask := ⟨0, 0⟩})
    (model : s.model = fun f => ArrayBindings.InitializerCells.flow s.context.model f s.cells)
    (start : file.first ≤ p)
    (legal : s.inputs.outputDomain p (booleanDeclarationFacts state) (booleanDeclarationFacts state).count) :
    let value := r.physical.out.read .condition s.inputs p (booleanDeclarationFacts state) (booleanDeclarationFacts state).count
    (value.value, value.reads) =
      (PackagePhysical.calls file r.static.condition s.cells).boolean file.prefixBytes state p first after s.catalog := by
  have selected := (packed_catalogue_operands r s actual declared p (booleanDeclarationFacts state) _ start legal).2
  change _ = (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes)
    (initializationContext state first after) s.catalog ⟨0, 0⟩ (booleanDeclarationFacts state) s.cells).boolean p
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, ← ctx]
  simpa only [CatalogOperands.calls, Site.lengths, policy, model] using selected

/-- Expression_Body invokes Function_Result_At at the cursor after its
opening parenthesis. Failed openings and every checked return field are
preserved by replacing the literal callee with the reached input reading. -/
theorem packed_expression_body (position : Nat) (mark : FunctionTypeResult)
    (policy : s.policy = NativeInput.ordinary) (model : s.model = s.context.model.flow)
    (domain : let p := fixedAfter file.prefixBytes position "(" false
      let f := ActiveFlow.initial s.context.model.scalarNames (Predicate.initialFacts s.context.model.hasArguments)
      p ≠ 0 → file.first ≤ p ∧ s.inputs.outputDomain p f f.count) :
    let f := ActiveFlow.initial s.context.model.scalarNames (Predicate.initialFacts s.context.model.hasArguments)
    let start := fixedAfter file.prefixBytes position "(" false
    NativeBody.implementation.eval file.prefixBytes (r.physical.inputCalls file s.inputs f) mark start =
      MainPhysical.expression file file.prefixBytes s.context.model position mark s.catalog := by
  unfold MainPhysical.expression
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  dsimp only [NativeBody.implementation, NativeBody.Tree.eval]
  split
  · rfl
  · rename_i opened
    obtain ⟨start, legal⟩ := domain opened
    have input := packed_catalogue_input r s actual declared (RoutineReturn.formal mark) _ _ start legal
    exact congrArg (NativeBody.close file.prefixBytes) (by simpa only [policy, model, Site.lengths] using input)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
