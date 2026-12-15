module

public import Silver.ProtectedCompletionRows

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame
open Compose PackageBindings ApplicationPackageBodies
open ScalarFunctions.ExpressionFunctions.PackageNative (RunExpression)

/-- Both arms install on the incoming signature table. The native signature
reader can replace formal and routine rows but cannot change the singleton or
its declaration counts. -/
theorem operation_count {expression calls text inner info}
    (live : (Completion.run expression calls text inner info).globals.position ≠ 0) :
    (Completion.run expression calls text inner info).info.protectedRoutineCount = info.protectedRoutineCount :=
  (Completion.advances live).2

/-- The protected while loop calls this package completion reader on the
actual private frame, passing every metadata update to the next iteration. -/
abbrev nativeStep (expression : RunExpression) (calls : Completion.Calls) : Step :=
  Completion.step expression calls

theorem native_body_read {expression calls text outer info result}
    (read : readBody (nativeStep expression calls) text outer info = result)
    (live : result.globals.position ≠ 0) : BodyRead (nativeStep expression calls) text outer info result :=
  readBody_source read live

end Silver.Packages.ProtectedObjects.BodyFrame
