module

public import Silver.ScalarCallMixedTextRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.StringPrefixes
open Compose Initializers Integer

/-- Both endpoints of a definitely null prefix come from the next leaf.
For a possibly nonnull prefix, bound the first index and the length
independently before checking the two extreme last indices. -/
def extend (left right : TextEstimate) : Option TextEstimate := do
  let size := left.length.add right.length
  if size.dynamicCount ≠ 0 then return ⟨size, .singleton 1, .singleton 0⟩
  let first := if left.length.staticLength = 0 then right.first
    else if left.length.minimumLength > 0 then left.first else left.first.join right.first
  let last := if left.length.staticLength = 0 then right.last else
    let low := first.lower + (size.minimumLength : Int) - 1
    let high := first.upper + (size.staticLength : Int) - 1
    if first.isEmpty || !(decide (InRange low ∧ InRange high)) then Interval.empty
    else if size.minimumLength = 0 then (Interval.mk low high).join right.last else ⟨low, high⟩
  if first.isEmpty || last.isEmpty then none else some ⟨size, first, last⟩

/-- An Image can have an empty Integer domain on an unreachable path. Its
zero lengths still participate in the scan. Every other source leaf already
has a typed length and endpoint estimate. -/
def leaf (names : TextNames) (caller : Caller) (check : Checker) (flow : Predicate.Flow) : TextTerm → Option TextEstimate
  | .image operand => do
    let bounds ← operand.infer check flow
    let size := LengthSummary.ofImage bounds
    return ⟨size, .singleton 1, ⟨size.minimumLength, size.staticLength⟩⟩
  | atom => atom.check names caller check flow

/-- Parentheses preserve the written order, including inside a right-hand
subexpression. The entire String operand starts with a null prefix. -/
def scan (names : TextNames) (caller : Caller) (check : Checker) (flow : Predicate.Flow) :
    TextTerm → TextEstimate → Option TextEstimate
  | .concatenate left right, before => do
    let middle ← scan names caller check flow left before
    scan names caller check flow right middle
  | atom, before => (leaf names caller check flow atom).bind (extend before)

def initial : TextEstimate := ⟨{}, .singleton 1, .singleton 0⟩

def operand (elaborating : Bool) (kind : TextKind) (names : TextNames) (caller : Caller)
    (check : Checker) (flow : Predicate.Flow) (term : TextTerm) : Bool :=
  match kind with
  | .character => true
  | .string => !elaborating || (scan names caller check flow term initial).isSome

def pair (elaborating : Bool) (kind : TextKind) (r : TextRelation) (caller : Caller)
    (check : Checker) (flow : Predicate.Flow) : Bool :=
  operand elaborating kind r.names caller check flow r.left && operand elaborating kind r.names caller check flow r.right

end Silver.ScalarFunctions.Occurrence.Mixed.StringPrefixes
