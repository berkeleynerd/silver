module

public import Silver.OutputSpecCertificate
public import Silver.OutputBodyCertificate
public import Silver.ScalarInitializerSingleSyntax
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate

theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  forms := by rw [Outer.rendered_tokens]; decide +kernel
  helper := by decide +kernel
  statements := by
    simp only [renderReadStatements, bodyCall, BodyCall.render, Adapter.adapterFunction, Adapter.Expr.render]
    decide +kernel
  scanStep := by rw [Outer.rendered_scan_step]; decide +kernel
  suffix := by rw [Outer.rendered_scan_suffix]; decide +kernel
  form := by rw [Outer.rendered_form_result]; decide +kernel
  member := by rw [Outer.rendered_is_member]; decide +kernel
  arguments := by rw [Outer.rendered_has_arguments]; decide +kernel
  assigned := by rw [Outer.rendered_has_assignment]; decide +kernel
  output := by rw [Outer.rendered_has_output]; decide +kernel
  executable := by decide +kernel


theorem actual_spec_checked : SpecChecked Silver.Source.outputSpecTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
