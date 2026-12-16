module

public import Silver.ApplicationEntrySourceRequirements
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageNames.EntryNative

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem actual : Checked Silver.Source.outputBodyTokens where
  wellTyped := trees
  meaning := interpreted
  introSpec := by decide +kernel
  introBody := by
    simp only [introducer, ApplicationNative.Body.render, ApplicationNative.Command.render]
    decide +kernel
  entrySpec := by decide +kernel
  entryBody := by decide +kernel
  guardSpec := by decide +kernel
  guardBody := by
    simp only [guardName, ApplicationNative.Body.render, ApplicationNative.Command.render]
    decide +kernel
  afterSpec := by decide +kernel
  afterBody := by decide +kernel
  freeSpec := by decide +kernel
  freeBody := by decide +kernel
  checkSpec := by decide +kernel
  checkBody := by
    simp only [check, ApplicationNative.Body.render, ApplicationNative.Command.render, ApplicationNative.Command.list, List.foldr,
      ApplicationNative.Command.renderElse]
    decide +kernel

end Silver.ApplicationPackageNames.EntryNative
