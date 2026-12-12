module

@[expose] public section

/-! Independent binary inputs. The driver, assessment and naming rules are
checked against these declarations, separately from the six runtime files. -/
namespace Silver.Source

def driver : String := include_str "../../src/silver.adb"
def assessment : String := include_str "../../src/silver_protected_report_evidence.ads"
def applicationReportMetadata : String := include_str "../../src/silver_application_report_metadata.ads"

end Silver.Source
