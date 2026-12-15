module

public import Silver.ApplicationPackageTypes
public import Silver.ScalarReadEffects

@[expose] public section

namespace Silver.ApplicationPackages
open ScalarReadEffects

/-- Body_Scan.Reads retains every state and direct-callee bit, including
slots beyond the active package prefixes. -/
def ApplicationScan.readEffect (scan : ApplicationScan) : ReadEffect :=
  ⟨scan.reads, scan.watchedObject, scan.queriesValidity, scan.directCallees⟩

def ApplicationScan.withReadEffect (scan : ApplicationScan) (reads : ReadEffect) : ApplicationScan :=
  {scan with
    reads := reads.stateReads
    watchedObject := reads.watchedObject
    queriesValidity := reads.queriesValidity
    directCallees := reads.directCallees}

@[simp] theorem ApplicationScan.readEffect_withReadEffect (scan : ApplicationScan) (reads : ReadEffect) :
    (scan.withReadEffect reads).readEffect = reads := rfl

end Silver.ApplicationPackages
