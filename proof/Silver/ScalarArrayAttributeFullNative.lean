module

public import Silver.ScalarArrayAttributeNative

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option backward.dsimp.instances true
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def fullGuard (test : Expr .truth) : Imperative.Command .fullResult :=
  .choose test (.returned .fullInvalid) .nothing

open Imperative in
def fullArrayAttributeBody : Body .fullResult :=
  let text : Expr .source := .variable "text"
  let first : Expr .number := .variable "first"
  let after : Expr .number := .variable "after"
  let attributeFirst : Expr .number := .variable "attribute_first"
  let attributeAfter : Expr .number := .variable "attribute_after"
  let target : Expr .number := .variable "target"
  let typeId : Expr .number := .variable "type_id"
  let arrays : Expr .arrays := .variable "arrays"
  let bounds : Expr .interval := .variable "bounds"
  let item := Expr.arrayBinding arrays target
  let named (word : String) := apply4 (.function .nameIs) text attributeFirst attributeAfter (.word word)
  ⟨"read_array_attribute", [
    constant .number "first" ["literal_position"] (apply2 (.function .skip) text (.variable "position")),
    constant .number "after" ["literal_position"] (apply2 (.function .nameAfter) text first),
    constant .number "attribute_first" ["literal_position"]
      (apply2 (.function .skip) text (apply3 (.function .symbol) text after (.characterVal 39))),
    constant .number "attribute_after" ["literal_position"] (apply2 (.function .nameAfter) text attributeFirst),
    constant .number "target" ["array_bindings", ".", "binding_count"]
      (apply4 (.function .arrayLookup) text arrays first after),
    constant .number "type_id" ["array_bindings", ".", "type_count"]
      (apply4 (.function .arrayTypeLookup) text (.field .arrayTypes arrays) first after),
    uninitialized .interval "bounds" ["scalars", ".", "interval"]],
    .list [
      fullGuard (.orElse (.orElse (.orElse (.orElse (.orElse
        (.eq first (.number 0)) (.le after first)) (.eq attributeFirst (.number 0)))
        (.le attributeAfter attributeFirst))
        (.ne (apply4 (.function .lookupDefault) text (.variable "names") first after) (.number 0)))
        (.group <| .andThen (.ne (.variable "mask_first") (.number 0))
          (apply5 (.function .equalName) text (.variable "mask_first") (.variable "mask_after") first after))),
      .choose (.ne target (.number 0))
        (.list [fullGuard (.field .arrayBooleanElements item), .assign "bounds" (.field .arrayBounds item)])
        (.choose (.ne typeId (.number 0))
          (.assign "bounds" (.field .typeBounds (.arrayType (.field .arrayTypes arrays) typeId)))
          (.returned .fullInvalid)),
      .choose (.variable "range_query")
        (fullGuard (.not (named "range")))
        (.choose (named "first")
          (.assign "bounds" (.app (.function .scalarSingleton) (.field .lower bounds)))
          (.choose (named "last")
            (.assign "bounds" (.app (.function .scalarSingleton) (.field .upper bounds)))
            (.choose (named "length")
              (.assign "bounds" (.app (.function .scalarSingleton)
                (.scalarValue (.intAdd (.group (.intSub (.wide (.field .upper bounds))
                  (.wide (.field .lower bounds)))) .intOne))))
              (.returned .fullInvalid)))),
      .returned (.fullResult attributeAfter bounds (.number 1) (.truth true) .noReads)]⟩

/-- Shape queries read no object values, including on the rejected branches. -/
def fullArrayAttributeEquation (calls : Calls) (text : Source) (position : Nat) (names : Environment)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (rangeQuery : Bool) : FullResult :=
  ⟨arrayAttributeEquation calls text position names arrays maskFirst maskAfter rangeQuery,
    ScalarReadEffects.noReads⟩

theorem fullArrayAttribute_wellFormed : fullArrayAttributeBody.wellFormed = true := by decide +kernel
theorem fullArrayAttribute_scoped : fullArrayAttributeBody.scoped arrayAttributeScope = true := by decide +kernel

theorem fullArrayAttribute_denotation (calls : Calls) (text : Source) (position : Nat) (names : Environment)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (rangeQuery : Bool) :
    fullArrayAttributeBody.eval calls ({text, position, names, arrays, maskFirst, maskAfter, rangeQuery} : Context).locals =
      fullArrayAttributeEquation calls text position names arrays maskFirst maskAfter rangeQuery := by
  dsimp +instances only [fullArrayAttributeBody, Imperative.Body.eval, Imperative.Command.list,
    Imperative.constant, Imperative.uninitialized, fullGuard, List.foldl, List.foldr,
    Imperative.Declaration.eval, Imperative.Command.eval, Expr.eval, Context.locals, Calls.get,
    Field.get, apply5, apply4, apply3, apply2, Locals.set]
  simp [fullArrayAttributeEquation, arrayAttributeEquation, arrayAttributeResultEquation,
    Bool.or_eq_true, Bool.and_eq_true, or_assoc, bool_false_guard, fullInvalid]
  all_goals repeat' (first | rfl | (solve | simp_all) | split)

end Silver.ScalarExpression.Native
