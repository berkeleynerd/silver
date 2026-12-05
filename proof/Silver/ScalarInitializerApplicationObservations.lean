module

public import Silver.ScalarInitializerApplicationReading
public import Silver.ScalarInitializerMainReadingAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Predicate Occurrence.Mixed ExpressionFunctions

/-- Source agreement of the package routines, Main-local routines, and Main
body identifies the checks and observable replies on every output environment. -/
theorem Program.Reading.observations_of_bodies {imports reader sources represented ambient answer}
    {first second : Program imports reader sources represented ambient answer}
    (routines : PackageNative.BodyAgreement (.packed sources .packageBody))
    (locals : Ordinary.LocalBodyAgreement (.packed sources .mainBody))
    (body : MainBlockAgreement (.packed sources .mainBody))
    (one : first.Reading) (two : second.Reading) :
    one.checks = two.checks ∧
      (∀ raw, (one.runtime raw).effects = (two.runtime raw).effects) ∧
      ∀ environment, one.observe environment = two.observe environment :=
  observations_of_readers routines (fun a b => SelectedBody.agree_of_bodies locals body a b) one two

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
