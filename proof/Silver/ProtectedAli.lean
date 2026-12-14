module

public import Silver.ProtectedAliNative

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali

/-! The checked source segment between Reaches_Singleton and the Why
reader. Each executable fragment is the one evaluated by Native.readUnits.
Fixed text supplies the surrounding declarations, contracts and comments.
Assess.body_exact checks the concatenation against the independent Ada
input. Native.refines proves the projected result on the producer domain. -/

open scoped Native

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def resolutionSource : Bytes :=
  driver_chars% r###"   --  Each expanded Ada name draws its components from the 4096-byte source
   --  budget. The extra bytes cover GNAT's separators, synthetic T and suffix.
   --  The producer's full version word must fit this same buffer.
   Max_Word : constant Positive := Packages.Max_Source_Length + 16;
   Version_Prefix : constant String := "### +++
  Native.quote (Tag.word .family) +++
  driver_chars% r###";
   Patch_First : constant Positive := Version_Prefix'Last + 1;
   subtype Word_Length is Natural range 0 .. Max_Word;
   type Word is record
      Data : String (1 .. Max_Word) := (others => ' ');
      Last : Word_Length := 0;
      Long : Boolean := False;
   end record;

"### +++
  Why.Native.wordSource +++
  driver_chars% r###"   function Spelling (Source : String; Name : Packages.Name_Span) return String
     with Post => Spelling'Result'First = 1
       and then Spelling'Result'Length <= Packages.Max_Source_Length
       and then (if Packages.Valid_Name (Source, Name) then
         Spelling'Result = Metadata.Folded (Source (Name.First .. Name.After - 1))
         else Spelling'Result'Length = 0);
   function Spelling (Source : String; Name : Packages.Name_Span) return String is
   begin
      "### +++
  Native.spellingCode.source +++
  driver_chars% r###"
   end Spelling;

   function Bounded_Names (Unit_Name, Object_Name : String) return Boolean is
     (Unit_Name'First = 1 and then Unit_Name'Length <= Packages.Max_Source_Length
      and then Object_Name'First = 1 and then Object_Name'Length <= 2 * Packages.Max_Source_Length + 2);

   Package_Root : constant := "### +++ Native.root.source +++
    driver_chars% r###";
   Function_Base : constant := "### +++ Native.functions.source +++
    driver_chars% r###";
   Procedure_Base : constant := "### +++ Native.procedures.source +++
    driver_chars% r###";
   Runtime_Base : constant := "### +++ Native.runtime.source +++
    driver_chars% r###";
   Unknown : constant := "### +++ Native.sentinel.source +++
    driver_chars% r###";
   subtype Symbol is Natural range 0 .. Unknown;
   subtype Runtime_Symbol is Symbol range Runtime_Base + 1 .. Unknown - 1;
   type Symbol_Set is array (Symbol) of Boolean with Pack;
   type Hash is array (1 .. 8) of Character;

"### +++
  Why.Native.numberSource +++
  Native.runtimeLookup.source +++
  driver_chars% r###"   type Row_Kind is
     (Other, Unit_Row, Dependency, Version_Row, GG_Row, Direct, Locking,
      Instance, End_Marker);
   type Unit_Version is (Header, Graph, Finished);
   type Parser is record
      Good : Boolean := True;
      Section : Unit_Version := Header;
      Kind : Row_Kind := Other;
      Field : Natural range 0 .. Unknown + 8 := 0;
      Owner : Symbol := Unknown;
      Seen_Owners, Targets : Symbol_Set := (others => False);
      Expected, Edges : Natural range 0 .. Unknown := 0;
      Unit_Body, Unit_Spec, Spec_Dependency, Has_Instance, Has_Locking_Call : Boolean := False;
      Spec_Hash : Hash := (others => ' ');
      Release : Word;
      Selected_Dependency, Is_Spec : Boolean := False;
   end record;

   function Is_Owner
     (Name : Symbol; Main : Boolean; Info : Packages.Metadata;
      Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata) return Boolean is
     "### +++
  Native.ownerTest.source +++
  driver_chars% r###";

   function Resolve
     (Item : Word; Source, Unit_Name, Object_Name : String; Info : Packages.Metadata;
      Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata) return Symbol
     with Pre => Bounded_Names (Unit_Name, Object_Name)
   is
   begin
"### +++
  Native.resolver.source +++
  driver_chars% r###"   end Resolve;

   function Source_Edge (Owner, Target : Symbol; Info : Packages.Metadata) return Boolean is
     "### +++
  Native.sourceTest.source +++
  driver_chars% r###";

   --  The local signature tables retain defining locations but no local
   --  call sets. Only Main or a later local can call a local. A function
   --  can call only functions, and the two tables have separate indices.
   function Local_Edge
     (Owner, Target : Symbol; Main_Functions : Functions.Metadata;
      Main_Procedures : Procedures.Metadata) return Boolean is
     "### +++
  Native.localTest.source +++
  driver_chars% r###"
     with Global => null;

"###

def consumeSource : Bytes :=
  driver_chars% r###"   procedure Consume_Word
     (State : in out Parser; Item : Word; Main : Boolean; Source, Stem, Unit_Name, Object_Name : String;
      Info : Packages.Metadata; Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata;
      Evidence : in out Receipt)
     with Pre => Stem'First = 1 and then Stem'Length <= Packages.Max_Source_Length
       and then Bounded_Names (Unit_Name, Object_Name)
   is
   begin
      "### +++
  Native.consumeWord.source +++
  driver_chars% "\n   end Consume_Word;\n\n"

def finishSource : Bytes :=
  driver_chars% r###"   procedure End_Line (State : in out Parser) with Global => null is
   begin
      "### +++
  Native.endLine.source +++
  driver_chars% "\n   end End_Line;\n\n"

def readSource : Bytes :=
  driver_chars% r###"   procedure Read_Unit
     (Final, Phase_One : String; Main : Boolean; Source, Stem, Unit_Name, Object_Name : String;
      Info : Packages.Metadata; Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata;
      Evidence : in out Receipt; Spec_Checksum : out Hash; Release : out Word; Good : out Boolean)
     with Pre => Silver_Platform.Valid_Path (Final) and then Silver_Platform.Valid_Path (Phase_One)
       and then Stem'First = 1 and then Stem'Length <= Packages.Max_Source_Length
       and then Bounded_Names (Unit_Name, Object_Name)
   is
      use Silver_Libc;
      Left, Right : System.Address;
      State : Parser;
      Item : Word;
      A, B : Interfaces.C.int;
      C : Character := ASCII.NUL;
      EOF : Boolean := False;
      Absolute_Dependency : Boolean := False;
   begin
      "### +++
  Native.reader.source +++
  driver_chars% "\n   end Read_Unit;\n\n"

def source : Bytes := resolutionSource +++ consumeSource +++ finishSource +++ readSource

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
