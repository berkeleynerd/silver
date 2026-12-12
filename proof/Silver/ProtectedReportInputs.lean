module

@[expose] public section

namespace Silver.Source

def assessmentBody : String := include_str "../../src/silver_protected_report_evidence.adb"
def applicationReportMetadataBody : String := include_str "../../src/silver_application_report_metadata.adb"

end Silver.Source
