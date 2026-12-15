module

public import Silver.PackageBindings

@[expose] public section

namespace Silver.PackageBindings

/-- The complete native guard retains ordinary metadata validity together
with the protected body and routine-count requirements. -/
theorem completeMetadata_valid {text : Text} {info : Metadata}
    (complete : completeMetadata text info = true) : validMetadata text info = true := by
  simp only [completeMetadata, Bool.and_eq_true] at complete
  exact complete.1.1.1

theorem completeMetadata_count {text : Text} {info : Metadata}
    (complete : completeMetadata text info = true) : info.completed = info.routines.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp complete).2

end Silver.PackageBindings
