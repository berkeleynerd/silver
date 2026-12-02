module

public import Silver.ScalarCallConditionNativeStringVisits

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringWalk
open Compose Initializers Integer NativeText StringReader Predicate ScalarReadEffects OutputStatement

abbrev atomAt {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand) (bodies : Bodies) (flow : Flow) :=
  fun p => ValueAtom.read text origin.names p (fun n => integerResult origin bodies flow (g.read n))

private theorem visit_reading {text : Source} (e : Bool) (read : Nat → Atom) (s : Fields) (rd : ReadEffect) (depth : Nat)
    {names caller checker flow p after term size} (awake : p ≠ 0) (span : p < after ∧ after ≤ text.length + 1)
    (source : ∃ estimate, StringLeaf.Reading text names caller checker flow p after term (read p) estimate)
    (inferred : term.inferLength names caller checker flow = some size)
    (charge : s.operands = 0 → s.length.staticLength = 0) (cost : s.operands + textOperandCount term ≤ maxExpressionOperands)
    (capacity : s.length.staticLength + size.staticLength ≤ maxSourceLength)
    (minimum : s.length.minimumLength + size.minimumLength ≤ maxSourceLength) :
    Visit text e read s rd p after depth (textOperandCount term) size
      (StringPrefixes.scan names caller checker flow term (prefixEstimate s)) := by
  obtain ⟨estimate,reading⟩ := source
  have matched := Option.some.inj (reading.length.symm.trans inferred)
  rw [← matched] at capacity minimum ⊢
  exact leaf_visit e read s rd depth awake span.1 span.2 reading charge cost capacity minimum

/-- Interpret every original String subtree from the current scanner prefix.
A nested right group retains the state of its actual left siblings. Source
subscripts, Images and call occurrences use their reached checked ranges. -/
theorem visit_syntax {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (checker : Checker) (e : Bool) (metadata : NamesBoundsValid origin.names.names)
    (counted : ∀ p v, g.At p v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    {kind p after t} (source : TextSyntax text origin.names g kind p after t) :
    kind = .string → p ≤ text.length + 1 → ComponentChecks origin.names bodies flow t.components checker →
    ∀ size, t.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow = some size →
    ∀ (s : Fields) (rd : ReadEffect) (depth : Nat), p ≠ 0 → (s.operands = 0 → s.length.staticLength = 0) →
      s.operands + textOperandCount t.term ≤ maxExpressionOperands → s.length.staticLength + size.staticLength ≤ maxSourceLength →
      s.length.minimumLength + size.minimumLength ≤ maxSourceLength →
      Visit text e (atomAt origin g bodies flow) s rd p after depth (textOperandCount t.term) size
        (StringPrefixes.scan (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow t.term (prefixEstimate s)) := by
  induction source with
  | characterLiteral | characterName | element => intro impossible; cases impossible
  | @stringLiteral p after bytes began quote literal =>
    intro _ bound _ size inferred s rd d awake charge cost cap minCap
    have typing := inferred
    change ((TextTerm.literal bytes).check _ _ _ _).map TextEstimate.length = some size at typing
    simp only [TextTerm.check] at typing
    split at typing
    · rename_i admitted
      have length := of_decide_eq_true (Bool.and_eq_true_iff.mp admitted).2
      have span := (TextSyntax.stringLiteral (ctx := origin.names) (integers := g) began quote literal).parts bound
      exact visit_reading e _ s rd d awake span.extent (StringLeaf.quoted origin.names (callerAt origin.names) checker flow _
        bound began quote literal length) inferred charge cost cap minCap
    · contradiction
  | @stringName p after target info name str plain =>
    intro _ bound _ size inferred s rd d awake charge cost cap minCap
    exact visit_reading e _ s rd d awake (name.extent bound) (StringLeaf.reference origin.names (callerAt origin.names) checker flow _
      bound name str plain metadata) inferred charge cost cap minCap
  | @image p start after operand head value close =>
    intro _ bound agreement size inferred s rd d awake charge cost cap minCap
    have span := (TextSyntax.image head value close).parts bound
    exact visit_reading e _ s rd d awake span.extent (StringLeaf.image origin g bodies flow checker bound head value close
      (counted _ _ value) (agreement ⟨start,operand⟩ List.mem_cons_self) inferred) inferred charge cost cap minCap
  | @slice p nameEnd start sep after target info a b name str fixed opened mark lo middle hi close static =>
    intro _ bound agreement size inferred s rd d awake charge cost cap minCap
    have span := (TextSyntax.slice name str fixed opened mark lo middle hi close static).parts bound
    have count : textOperandCount (.slice target a.value.term b.value.term) ≤ maxExpressionOperands := Nat.le_trans (Nat.le_add_left _ _) cost
    have capacity : size.staticLength ≤ maxSourceLength := by omega
    exact visit_reading e _ s rd d awake span.extent (StringLeaf.slice origin g bodies flow checker bound name str fixed opened mark
      lo middle hi close static count (agreement ⟨start,a⟩ List.mem_cons_self)
      (agreement ⟨sep,b⟩ (List.mem_cons_of_mem _ List.mem_cons_self)) inferred capacity) inferred charge cost cap minCap
  | @grouped kind p start innerEnd after t opening child closing ih =>
    intro string bound agreement size inferred s rd d awake charge cost cap minCap
    have begin := symbol_extent bound opening
    have inside := (child.parts begin.2).extent
    have openStep := opened (s := s) (d := d) (rd := rd) (e := e) (read := atomAt origin g bodies flow) opening bound
    cases ih string begin.2 agreement size inferred s rd (d+1) (by omega) charge cost cap minCap with
    | rejected elaborating failed walk => exact .rejected elaborating failed (openStep.trans walk)
    | readTo out effect length count geometry walk =>
      exact .readTo out effect length count geometry (openStep.trans (walk.trans (closed closing inside.2)))
  | @concatenate p next leftEnd after front back left amp right il ir =>
    intro _ bound agreement size inferred s rd depth awake charge cost capacity minimum
    have a := (left.parts bound).extent
    have delimiter := symbol_extent a.2 amp
    change ((front.term.inferLength _ _ _ _).bind fun l => (back.term.inferLength _ _ _ _).bind fun r => some (l.add r)) = some size at inferred
    obtain ⟨ls,l,rest⟩ := Option.bind_eq_some_iff.mp inferred
    obtain ⟨rs,r,finish⟩ := Option.bind_eq_some_iff.mp rest
    cases finish
    change s.operands + (textOperandCount front.term + textOperandCount back.term) ≤ maxExpressionOperands at cost
    change s.length.staticLength + (ls.staticLength + rs.staticLength) ≤ maxSourceLength at capacity
    change s.length.minimumLength + (ls.minimumLength + rs.minimumLength) ≤ maxSourceLength at minimum
    cases il rfl bound (fun c m => agreement c (List.mem_append_left _ m)) ls l s rd depth awake charge
      (by omega) (by omega) (by omega) with
    | rejected elaborating failed walk =>
      refine .rejected elaborating ?_ walk
      change (StringPrefixes.scan _ _ _ _ front.term _).bind _ = none
      rw [failed]; rfl
    | readTo mid effect length count leftGeometry first =>
      have nextCapacity := congrArg LengthSummary.staticLength length
      have nextMinimum := congrArg LengthSummary.minimumLength length
      change mid.length.staticLength = s.length.staticLength + ls.staticLength at nextCapacity
      change mid.length.minimumLength = s.length.minimumLength + ls.minimumLength at nextMinimum
      have paid := cost_positive front.term
      have continued := first.trans (joined amp a.2)
      cases ir rfl delimiter.2 (fun c m => agreement c (List.mem_append_right _ m)) rs r mid effect depth (by omega)
        (by intro zero; omega) (by omega) (by omega) (by omega) with
      | rejected elaborating failed walk =>
        refine .rejected elaborating ?_ (continued.trans walk)
        change (StringPrefixes.scan _ _ _ _ front.term _).bind _ = none
        rw [leftGeometry elaborating]
        exact failed
      | readTo out effectOut lengthOut countOut rightGeometry walk =>
        refine .readTo out effectOut ?_ ?_ ?_ (continued.trans walk)
        · rw [lengthOut,length,LengthSummary.add_assoc]
        · change out.operands = s.operands + (textOperandCount front.term + textOperandCount back.term)
          omega
        · intro enabled
          change (StringPrefixes.scan _ _ _ _ front.term _).bind _ = some _
          rw [leftGeometry enabled]
          exact rightGeometry enabled

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringWalk
