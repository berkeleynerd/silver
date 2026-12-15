module

public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ApplicationPackageDeclarations.ReaderSourceChecks
open SourceBridge

/- The record spelling is independent of the procedure-signature interpreter. -/
def exportItemRecord : List String := expectedTokens "record Name : Name_Span := No_Name; Kind : Export_Kind := Integer_Subtype; Bounds : Silver_Scalars.Interval := Silver_Scalars.Empty; Type_Name : Name_Span := No_Name; Type_Identity : Type_Id := Integer_Type; Initializer_First, Initializer_After : Literal_Position := 0; Boolean_Value : Boolean := False; end record"

end Silver.ApplicationPackageDeclarations.ReaderSourceChecks
