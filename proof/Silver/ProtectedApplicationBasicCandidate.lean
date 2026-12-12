module

public import Silver.ProtectedApplicationBasicTokens
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def candidate : List String := ["function", "application_basic"] ++ Tokens.header ++ ["is"] ++ Tokens.body

theorem candidate_checked : Checked candidate where
  header := by rw [Tokens.rendered_header]; decide +kernel
  body := by rw [Tokens.rendered_body]; decide +kernel

end Silver.Packages.ProtectedObjects.ApplicationBasic
