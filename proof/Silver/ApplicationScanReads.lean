module

public import Silver.ApplicationPackageTypes
public import Silver.ScalarReadEffects

@[expose] public section

namespace Silver.ApplicationPackages
open ScalarReadEffects

/-- The three components of Body_Scan.Reads. The state mask retains every
native bit, including slots beyond the active package prefix. -/
def ApplicationScan.readEffect (scan : ApplicationScan) : ReadEffect :=
  ⟨scan.reads, scan.watchedObject, scan.queriesValidity⟩

def ApplicationScan.withReadEffect (scan : ApplicationScan) (reads : ReadEffect) : ApplicationScan :=
  {scan with
    reads := reads.stateReads
    watchedObject := reads.watchedObject
    queriesValidity := reads.queriesValidity}

@[simp] theorem ApplicationScan.readEffect_withReadEffect (scan : ApplicationScan) (reads : ReadEffect) :
    (scan.withReadEffect reads).readEffect = reads := rfl

end Silver.ApplicationPackages
