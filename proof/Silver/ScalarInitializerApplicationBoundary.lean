module

public import Silver.ScalarInitializerApplicationProgram
public import Silver.ApplicationAdmissionChargeSourceShape
public import Silver.OutputExpressions

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions ApplicationAdmission

/-- Imported native primitives for the alphabet and source-wide work budget
used before the original specification, body, and Main readers are entered. -/
structure OuterReaders where
  chargeCalls : Compose.Expressions.Calls
  chargeDomain : StateDomain
  chargeEquations : RawHelperEquations chargeCalls (domain := chargeDomain)
  outputCalls : Output.Calls
  output : Output.PrimitiveCalls
  outputSource : Output.Expressions.PrimitiveInterpretation outputCalls output

def OuterReaders.install (outer : OuterReaders) (base : Imports) : Imports :=
  {base with allowedSource := outer.output.allowed, chargeUnit := ApplicationAdmission.chargeUnit}

theorem OuterReaders.alphabet (outer : OuterReaders) (base : Imports) (text : Source) :
    (outer.install base).allowedSource text = text.all allowedCharacter :=
  (Output.Expressions.primitive_interpreted_equations outer.outputCalls outer.output outer.outputSource).allowed text

theorem OuterReaders.budget (outer : OuterReaders) (base : Imports) {tokens : List String}
    (checked : Charge.SourceChecks.Checked tokens) (text : Source) (valid : ValidText text) (remaining : Nat)
    (prior : Compose.Expressions.Locals) (result : ChargeResult) :
    ApplicationPackageBodies.SourceChecks.ordinaryProcedure "charge_unit" tokens = some Charge.body.render ∧
      (Charge.body.Exec outer.chargeCalls (Charge.inputLocals prior text remaining) (fun after => result = Charge.output after) ↔
        result = (outer.install base).chargeUnit text remaining) :=
  checked.meaning outer.chargeCalls outer.chargeEquations text valid remaining prior result

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
