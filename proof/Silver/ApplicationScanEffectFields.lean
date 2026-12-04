module

public import Silver.ApplicationScanReads

@[expose] public section

namespace Silver.ApplicationPackages

/-- Each assignment copies one whole Ada field between scans with different
discriminants. The read field includes state reads and both observations. -/
inductive ScanEffectField | reads | writes | directUses | calledUses | outputOnInvalid

def ScanEffectField.all : List ScanEffectField := [.reads, .writes, .directUses, .calledUses, .outputOnInvalid]

def ScanEffectField.name : ScanEffectField → String
  | .reads => "reads"
  | .writes => "writes"
  | .directUses => "direct_uses"
  | .calledUses => "called_uses"
  | .outputOnInvalid => "output_on_invalid"

def ScanEffectField.copy (source target : ApplicationScan) : ScanEffectField → ApplicationScan
  | .reads => target.withReadEffect source.readEffect
  | .writes => {target with writes := source.writes}
  | .directUses => {target with scan := {target.scan with directUses := source.scan.directUses}}
  | .calledUses => {target with scan := {target.scan with calledUses := source.scan.calledUses}}
  | .outputOnInvalid => {target with scan := {target.scan with outputOnInvalid := source.scan.outputOnInvalid}}

def ScanEffectField.render (field : ScanEffectField) (source target : List String) : List String :=
  target ++ [".", field.name, ":="] ++ source ++ [".", field.name, ";"]

def ScanEffectField.copyAll (source target : ApplicationScan) : ApplicationScan :=
  all.foldl (fun scan field => field.copy source scan) target

end Silver.ApplicationPackages
