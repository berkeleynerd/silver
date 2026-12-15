module

public import Silver.ApplicationPackageNamesBodies

@[expose] public section

namespace Silver.ApplicationPackageNames.Native
open Compose ApplicationNative

set_option backward.dsimp.instances true
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- These equations expose every primitive call. They are not assumptions about
an admitted parser result or a whole helper's source-independent meaning. -/
def wordEquation (calls : Calls) (text : Source) (position : Nat) (word : String) : Nat :=
  let first := calls.skip text position
  let after := calls.nameAfter text first
  if decide (first ≠ 0) && decide (after > first) && calls.nameIs text first after word then after else 0

def pragmaEquation (calls : Calls) (text : Source) (position : Nat) : Nat :=
  calls.takeToken text
    (calls.takeToken text
      (calls.takeToken text
        (calls.takeToken text
          (calls.takeToken text (calls.takeToken text position (.word "pragma")) (.word "spark_mode"))
          (.symbol "(")) (.word "on")) (.symbol ")")) (.symbol ";")

def allowedEquation (calls : Calls) (text : Source) (name : PackageBindings.NameSpan) : Bool :=
  calls.validName text name && !calls.forbidden text name.first name.after &&
    !calls.nameIs text name.first name.after "main" &&
    !calls.nameIs text name.first name.after "ada" &&
    !calls.nameIs text name.first name.after "interfaces" &&
    !calls.nameIs text name.first name.after "system" &&
    !calls.nameIs text name.first name.after "gnat" &&
    !calls.nameIs text name.first name.after "calendar" &&
    !calls.nameIs text name.first name.after "text_io" &&
    !calls.nameIs text name.first name.after "directio" &&
    !calls.nameIs text name.first name.after "ioexcept" &&
    !calls.nameIs text name.first name.after "machcode" &&
    !calls.nameIs text name.first name.after "sequenio" &&
    !calls.nameIs text name.first name.after "unchconv" &&
    !calls.nameIs text name.first name.after "unchdeal" &&
    !calls.nameIs text name.first name.after "interfac" &&
    !calls.nameIs text name.first name.after "silver_arguments" &&
    !calls.nameIs text name.first name.after "silver_output_libc" &&
    !calls.nameIs text name.first name.after "silver_runtime" &&
    !calls.nameIs text name.first name.after "boolean" &&
    !calls.nameIs text name.first name.after "false" &&
    !calls.nameIs text name.first name.after "true" &&
    !calls.nameIs text name.first name.after "integer" &&
    !calls.nameIs text name.first name.after "natural" &&
    !calls.nameIs text name.first name.after "positive" &&
    !calls.nameIs text name.first name.after "short_short_integer" &&
    !calls.nameIs text name.first name.after "short_integer" &&
    !calls.nameIs text name.first name.after "long_integer" &&
    !calls.nameIs text name.first name.after "long_long_integer" &&
    !calls.nameIs text name.first name.after "long_long_long_integer" &&
    !calls.nameIs text name.first name.after "short_float" &&
    !calls.nameIs text name.first name.after "float" &&
    !calls.nameIs text name.first name.after "long_float" &&
    !calls.nameIs text name.first name.after "long_long_float" &&
    !calls.nameIs text name.first name.after "character" &&
    !calls.nameIs text name.first name.after "wide_character" &&
    !calls.nameIs text name.first name.after "wide_wide_character" &&
    !calls.nameIs text name.first name.after "string" &&
    !calls.nameIs text name.first name.after "wide_string" &&
    !calls.nameIs text name.first name.after "wide_wide_string" &&
    !calls.nameIs text name.first name.after "duration" &&
    !calls.nameIs text name.first name.after "constraint_error" &&
    !calls.nameIs text name.first name.after "program_error" &&
    !calls.nameIs text name.first name.after "storage_error" &&
    !calls.nameIs text name.first name.after "tasking_error" &&
    !calls.nameIs text name.first name.after "numeric_error" &&
    !calls.nameIs text name.first name.after "ascii"

def freshEquation (calls : Calls) (text : Source) (info : PackageBindings.Metadata)
    (name : PackageBindings.NameSpan) (member : Bool := false) : Bool :=
  calls.validName text name && !calls.forbidden text name.first name.after &&
    !calls.sameName text name ⟨info.nameFirst, info.nameAfter⟩ &&
    !calls.sameName text name info.protectedObject &&
    (member || decide (calls.lookupExport text info name = 0)) &&
    (List.range info.states.length).all (fun index =>
      if decide (index + 1 ≤ info.protectedStateCount) = member then
        !calls.sameName text name (info.stateAt (index + 1)).name
      else true) &&
    (List.range info.routines.length).all (fun index =>
      if decide (index + 1 ≤ info.protectedRoutineCount) = member then
        !calls.sameName text name (info.routineAt (index + 1)).specName
      else true)

def typeEquation (calls : Calls) (text : Source) (frame : ParserState)
    (info : PackageBindings.Metadata) (position : Nat) : PackageTypeResult :=
  let first := calls.skip text position
  let last := calls.nameAfter text first
  let value := calls.functionType text frame position
  let exportId := calls.lookupExport text info ⟨first,last⟩
  if !calls.validName text ⟨first,last⟩ || decide (value.after ≠ last) then {}
  else if value.kind = .boolean then ⟨⟨first,last⟩,last,value.kind,.full,0⟩
  else if calls.nameIs text first last "integer" then ⟨⟨first,last⟩,last,value.kind,value.bounds,1⟩
  else if exportId ≠ 0 ∧ (info.exportAt exportId).kind = .integerSubtype then
    ⟨⟨first,last⟩,last,value.kind,value.bounds,exportId+1⟩
  else {}

theorem word_denotation (calls : Calls) (text : Source) (position : Nat) (word : String) :
    packageWordBody.eval calls.get ({text,position,word} : Inputs).locals = wordEquation calls text position word := by
  dsimp only [packageWordBody, constant, Body.eval, Declaration.eval, Declaration.names, Command.eval, packageWordResult,
    conjunction, apply2, apply4, Expr.eval, Calls.get, Inputs.locals, Locals.set,
    Native.text, Native.position, Native.first, Native.after, wordEquation, List.foldl, List.foldr]
  simp

theorem pragma_denotation (calls : Calls) (text : Source) (position : Nat) :
    sparkPragmaBody.eval calls.get ({text,position} : Inputs).locals = pragmaEquation calls text position := by
  rfl

theorem allowed_denotation (calls : Calls) (text : Source) (name : PackageBindings.NameSpan) :
    nameAllowedBody.eval calls.get ({text,name} : Inputs).locals = allowedEquation calls text name := by
  rfl

theorem fresh_denotation (calls : Calls) (text : Source) (info : PackageBindings.Metadata)
    (name : PackageBindings.NameSpan) (member : Bool := false) :
    nameFreshBody.eval calls.get ({text,info,name, protectedMember := member} : Inputs).locals = freshEquation calls text info name member := by
  dsimp only [nameFreshBody, conjunction, apply2, apply3, Expr.eval, Calls.get, Inputs.locals, Locals.set,
    Native.text, Native.info, Native.name, Field.get, Index.get, freshEquation, List.foldl, List.foldr]
  simp [Nat.add_comm]

theorem outer_denotation (calls : Calls) (info : PackageBindings.Metadata) (name : PackageBindings.NameSpan) :
    outerDeclarationBody.eval calls.get ({info,name} : Inputs).locals = outerDeclaration info name := by
  dsimp only [outerDeclarationBody, Expr.eval, Inputs.locals, Locals.set,
    Native.info, Native.name, Field.get, Index.get, outerDeclaration]
  simp [Nat.add_comm, Bool.beq_eq_decide_eq]

theorem type_denotation (calls : Calls) (text : Source) (frame : ParserState)
    (info : PackageBindings.Metadata) (position : Nat) :
    packageTypeBody.eval calls.get ({text,frame,info,position} : Inputs).locals = typeEquation calls text frame info position := by
  dsimp only [packageTypeBody, constant, Body.eval, Declaration.eval, Declaration.names, Command.eval,
    typeRejected, typeBoolean, typeInteger, typeExport, typeResult,
    apply2, apply3, apply4, Expr.eval, Calls.get, Inputs.locals, Locals.set, Field.get, Index.get,
    Native.text, Native.frame, Native.info, Native.position, Native.first, Native.last,
    Native.value, Native.exportId, typeEquation, List.foldl, List.foldr]
  simp

def modelCalls : Calls where
  skip := skipAt
  nameAfter := Compose.nameAfter
  takeToken text position token := fixedAfter text position (Expressions.spelling token) (Expressions.isWord token)
  nameIs text first after word := Named.nameIs text first after (word.toList.map Char.toNat)
  forbidden := Named.forbiddenName
  validName text name := PackageBindings.validName (metadataText text) name
  sameName text left right := PackageBindings.sameName (metadataText text) left right
  lookupExport text info name := PackageBindings.lookupExport (metadataText text) info name
  lookupState text info name := PackageBindings.lookupState (metadataText text) info name
  functionType := functionTypeAt

theorem model_word (text : Source) (position : Nat) (word : String) :
    wordEquation modelCalls text position word = packageWord text position word := by
  unfold wordEquation modelCalls packageWord
  by_cases first : skipAt text position = 0
  · simp [first]
  · by_cases advanced : skipAt text position < Compose.nameAfter text (skipAt text position)
    · simp [first, advanced]
    · simp [first, advanced]

theorem model_pragma (text : Source) (position : Nat) :
    pragmaEquation modelCalls text position = sparkPragmaAfter text position := rfl

theorem model_allowed (text : Source) (name : PackageBindings.NameSpan) :
    allowedEquation modelCalls text name = packageNameAllowed text name := rfl

theorem model_fresh (text : Source) (info : PackageBindings.Metadata) (name : PackageBindings.NameSpan) :
    freshEquation modelCalls text info name = packageNameFresh text info name := rfl

theorem model_type (text : Source) (frame : ParserState) (info : PackageBindings.Metadata) (position : Nat) :
    typeEquation modelCalls text frame info position = packageTypeAt text frame info position := rfl

end Silver.ApplicationPackageNames.Native
