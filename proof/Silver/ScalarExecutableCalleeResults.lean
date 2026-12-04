module

public import Silver.ScalarExecutableCalleeLocals
public import Silver.ScalarInitializerMainWalk

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Predicate Compose Packages Initializers ExpressionFunctions

theorem expressionResultClosed {file ctx catalog mask model bodies mode facts caller start result}
    (closed : ClosedTextContext ctx) (bounded : start ≤ file.prefixBytes.length + 1)
    (source : Result.OriginalAt (file := file)
      (PackageShape.reachedDeclaration (reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)) mode facts)
      caller start result) : ClosedInput result.originalInput.value := by
  cases result with
  | integer => exact (integerSites mode (facts := facts) bounded source.1).closed closed
  | boolean =>
    obtain ⟨term, read, same⟩ := source.1
    have original := (conditionSites mode bounded read).closed closed
    rw [same] at original
    exact original

private theorem expressionBodyClosed {file ctx catalog mask model bodies mode facts caller static p flow domain body}
    (closed : ClosedTextContext ctx)
    (source : ExpressionFunctions.readBody (PackageShape.reachedDeclaration
      (reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)) mode facts)
      caller static p flow domain = some body) : ClosedInput body.result.originalInput.value := by
  unfold ExpressionFunctions.readBody at source
  dsimp only at source
  split at source
  · contradiction
  · obtain ⟨v, read, done⟩ := Option.bind_eq_some_iff.mp source
    split at done
    · contradiction
    · cases done
      have bounded := fixedAfter_result_bound file.prefixBytes p "(" false (by decide)
      unfold readResult at read
      split at read
      · contradiction
      · cases domain with
        | array => contradiction
        | integer =>
          obtain ⟨value, parsed, done⟩ := Option.bind_eq_some_iff.mp read
          split at done
          · cases done
            exact (integerSites mode (facts := facts) bounded ((Grammar.recognizes _ bounded).mp (checkedIntegerRead (file := file) parsed))).closed closed
          · contradiction
        | boolean =>
          obtain ⟨value, parsed, same⟩ := Option.map_eq_some_iff.mp read
          cases same
          obtain ⟨condition, chosen, same⟩ := (Grammar.recognizes _ bounded).mp (checkedBooleanRead parsed)
          have term := (conditionSites mode bounded chosen).closed closed
          rw [same] at term
          exact term

/-- A physical expression body determines its own return operand. The
successful original header constructs a fresh closed argument frame even
when a surrounding Main has String objects or command-line inputs. -/
theorem localExpressionClosed {p s body} (source : MainWalk.ExpressionAt p s body) :
    ClosedInput body.result.originalInput.value := by
  let text := p.file.prefixBytes
  let header := functionHeaderFrame text s.parser p.arguments
  let bound := parameterFrame text header
  let ctx := boundContext header bound
  have read := source.read
  unfold readLocal at read
  split at read
  · rename_i checked
    obtain ⟨original, parsed, done⟩ := Option.bind_eq_some_iff.mp read
    split at done
    · cases done
      have h : ClosedHeaderAt text s.parser p.arguments false header := .function checked.2.1
      have params : ParameterFramesAt header header.firstParameter bound := parameterFrames_reading checked.2.2.2.2
      have fields := params.fields
      have pure := congrArg ParserState.pure fields
      have dynamic := congrArg ParserState.dynamicFirst fields
      have names := congrArg ParserState.names fields
      change bound.pure = header.pure at pure
      change bound.dynamicFirst = header.dynamicFirst at dynamic
      change bound.names = header.names at names
      have closed : ClosedTextContext ctx :=
        ⟨pure.trans (Ordinary.header_pure h), by
            change decide (bound.dynamicFirst ≠ 0) = false
            rw [dynamic.trans h.emptyObjects.2.2.2]
            rfl,
          names.trans h.emptyObjects.2.2.1⟩
      exact expressionBodyClosed (file := p.file) closed parsed
    · contradiction
  · contradiction

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
