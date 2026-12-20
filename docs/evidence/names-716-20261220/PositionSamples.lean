module

public import Silver.PositionMeaning
public meta import Silver.CertificateWitness
public import Silver.FunctionDeclarationRecordTypes

@[expose] public section

namespace Silver.PositionSamples
open ProcedureBindings ProcedureBindings.Native.Relative

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- A compact candidate for the leading trivia and the shared 284 bytes.
    The kernel checks the character list against each whole original. -/
def original (lines spaces : Nat) : List Char :=
  (List.replicate lines (List.replicate 63 ' ' ++ ['\n'])).flatten ++
  List.replicate spaces ' ' ++
  ['w', 'i', 't', 'h', ' ', 'S', 'i', 'l', 'v', 'e', 'r', '_', 'I', 'O', ';', '\n',
   'p', 'r', 'o', 'c', 'e', 'd', 'u', 'r', 'e', ' ', 'M', 'a', 'i', 'n', ' ', 'i',
   's', '\n', ' ', ' ', ' ', 'p', 'r', 'a', 'g', 'm', 'a', ' ', 'S', 'P', 'A', 'R',
   'K', '_', 'M', 'o', 'd', 'e', ' ', '(', 'O', 'n', ')', ';', '\n', ' ', ' ', ' ',
   's', 'u', 'b', 't', 'y', 'p', 'e', ' ', 'S', 'm', 'a', 'l', 'l', ' ', 'i', 's',
   ' ', 'I', 'n', 't', 'e', 'g', 'e', 'r', ' ', 'r', 'a', 'n', 'g', 'e', ' ', '0',
   ' ', '.', '.', ' ', '9', ';', '\n', ' ', ' ', ' ', 'p', 'r', 'o', 'c', 'e', 'd',
   'u', 'r', 'e', ' ', 'U', 'p', 'd', 'a', 't', 'e', ' ', '(', 'X', ' ', ':', ' ',
   'i', 'n', ' ', 'o', 'u', 't', ' ', 'S', 'm', 'a', 'l', 'l', ')', ' ', 'i', 's',
   '\n', ' ', ' ', ' ', 'b', 'e', 'g', 'i', 'n', '\n', ' ', ' ', ' ', ' ', ' ', ' ',
   'i', 'f', ' ', 'X', ' ', '<', ' ', '9', ' ', 't', 'h', 'e', 'n', '\n', ' ', ' ',
   ' ', ' ', ' ', ' ', ' ', ' ', ' ', 'X', ' ', ':', '=', ' ', '(', 'X', ' ', '+',
   ' ', '1', ')', ';', '\n', ' ', ' ', ' ', ' ', ' ', ' ', 'e', 'n', 'd', ' ', 'i',
   'f', ';', '\n', ' ', ' ', ' ', 'e', 'n', 'd', ' ', 'U', 'p', 'd', 'a', 't', 'e',
   ';', '\n', ' ', ' ', ' ', 'V', 'a', 'l', 'u', 'e', ' ', ':', ' ', 'S', 'm', 'a',
   'l', 'l', ' ', ':', '=', ' ', '1', ';', '\n', 'b', 'e', 'g', 'i', 'n', '\n', ' ',
   ' ', ' ', 'U', 'p', 'd', 'a', 't', 'e', ' ', '(', 'V', 'a', 'l', 'u', 'e', ')',
   ';', '\n', 'e', 'n', 'd', ' ', 'M', 'a', 'i', 'n', ';', '\n']

def edge : Source := (original 59 36).map Char.toNat
def later : Source := (original 62 13).map Char.toNat

theorem edge_bytes : (include_str "../main-4096.adb").toList.map Char.toNat = edge := by
  have full : (include_str "../main-4096.adb").toList = original 59 36 := by
    kernel_exact (String.toList_ofList (l := original 59 36))
  exact congrArg (List.map Char.toNat) full

theorem later_bytes : (include_str "../main-4265.adb").toList.map Char.toNat = later := by
  have full : (include_str "../main-4265.adb").toList = original 62 13 := by
    kernel_exact (String.toList_ofList (l := original 62 13))
  exact congrArg (List.map Char.toNat) full

def proc (p : Nat) : Signature := ⟨p, p + 6, 1, 1, {}⟩
def arg (f : Nat) : Formal := ⟨f, f + 1, .integer, ⟨0, 9⟩, .inputOutput, 0⟩
def table (p f : Nat) : Metadata := ⟨[proc p], [arg f]⟩

/-- Record the actual bytes, separately from case-insensitive comparison.
    p and f are definitions. c is a call and x is a use inside the guard. -/
structure Sample (limit : Nat) (t : Source) (p f c x : Nat) : Prop where
  size : t.length = limit
  valid : ValidMetadata t (table p f)
  call : NameSpan t c (c + 6)
  use : NameSpan t x (x + 1)
  procedureBytes : Named.span t p (p + 6) = [85, 112, 100, 97, 116, 101]
  formalBytes : Named.span t f (f + 1) = [88]
  callBytes : Named.span t c (c + 6) = [85, 112, 100, 97, 116, 101]
  useBytes : Named.span t x (x + 1) = [88]

theorem edge_sample : Sample 4096 edge 3929 3937 4071 3976 := by
  constructor <;> decide +kernel

theorem later_sample : Sample 4265 later 4098 4106 4240 4145 := by
  constructor <;> decide +kernel

structure Results (calls : Native.Calls) (t : Source) (p f c x : Nat) : Prop where
  install : calls.append (calls.appendFormal {} (arg f)) (proc p) = table p f
  guard : calls.validMetadata t (table p f) = true
  definition : calls.lookup t (table p f) p (p + 6) = 1
  callee : calls.lookup t (table p f) c (c + 6) = 1
  miss : calls.lookup t (table p f) f (f + 1) = 0
  sentinel : calls.lookup t (table p f) 0 0 = 0
  endCursor : calls.lookup t (table p f) (t.length + 1) (t.length + 1) = 0
  procedureName : calls.equalName t p (p + 6) c (c + 6) = true
  formalName : calls.equalName t f (f + 1) x (x + 1) = true

theorem one {limit calls t p f} (h : Correct limit calls) (tv : ValidText limit t)
    (valid : ValidMetadata t (table p f)) (a b : Nat) (ab : NameSpan t a b) :
    calls.lookup t (table p f) a b = if Named.equalName t p (p + 6) a b then 1 else 0 := by
  obtain ⟨pos, lt, bound⟩ := ab
  rw [h.lookup t tv _ valid a b (by omega) bound]
  have good : ¬ (a = 0 ∨ b ≤ a) := by omega
  simp [lookup, lookupFrom, signature, table, proc, good]

theorem sample_results {limit t p f c x calls names}
    (s : Sample limit t p f c x) (interpreted : Interpreted limit calls names) :
    Results calls t p f c x := by
  have h := complete interpreted
  have pv : ValidSignature t (table p f) (proc p) := s.valid.2.2.2 _ (by simp [table])
  have fv : ValidFormal t (arg f) := s.valid.2.2.1 _ (by simp [table])
  have pn : NameSpan t p (p + 6) := pv.1
  have fn : NameSpan t f (f + 1) := fv.1
  have tv : ValidText limit t := ⟨by have := pn.2.2; omega, Nat.le_of_eq s.size⟩
  have typed := typed_of_valid tv s.valid
  have pt := typed.2.2.2 (proc p) (by simp [table])
  have ft := typed.2.2.1 (arg f) (by simp [table])
  have base := typed_of_valid tv (valid_empty t)
  have first := typed_of_valid tv (appendFormal_valid (valid_empty t) (by decide) fv)
  have callEq : Named.canonicalName t p (p + 6) = Named.canonicalName t c (c + 6) := by
    rw [Named.canonicalName, Named.canonicalName, s.procedureBytes, s.callBytes]
  have pe := Named.equalName_iff t p (p + 6) p (p + 6) pn.1 (by omega) pn.2.2 pn.1 (by omega) pn.2.2
  have ce := Named.equalName_iff t p (p + 6) c (c + 6) pn.1 (by omega) pn.2.2 s.call.1 (by omega) s.call.2.2
  constructor
  · rw [h.appendFormal _ base _ ft (by decide), h.append _ first _ pt (show 0 < maxProcedures by decide)]
    rfl
  · rw [h.validMetadata _ tv _ typed, decide_eq_true_eq]
    exact s.valid
  · rw [one h tv s.valid _ _ pn, ite_eq_left (pe.mpr rfl)]
  · rw [one h tv s.valid _ _ s.call, ite_eq_left (ce.mpr callEq)]
  · rw [one h tv s.valid _ _ fn]
    simp [Named.equalName]
  · rw [h.lookup _ tv _ s.valid _ _ (by omega) (by omega)]
    simp [lookup, lookupFrom, table]
  · rw [h.lookup _ tv _ s.valid _ _ (by omega) (by omega)]
    simp [lookup, lookupFrom, table]
  · exact (h.canonical _ tv _ _ _ _ pn s.call).mpr callEq
  · apply (h.canonical _ tv _ _ _ _ fn s.use).mpr
    rw [Named.canonicalName, Named.canonicalName, s.formalBytes, s.useBytes]

theorem model_results :
    Results Native.modelCalls edge 3929 3937 4071 3976 ∧
    Results Native.modelCalls later 4098 4106 4240 4145 :=
  ⟨sample_results edge_sample (model 4096 Named.Expressions.modelCalls),
   sample_results later_sample (model 4265 Named.Expressions.modelCalls)⟩

/-- Native domains still used by parameter_step_imports. Neither changing
    the metadata equations nor supplying an otherwise good parser state
    can satisfy the old predicates for this table and input. -/
theorem caller_boundary :
    ¬ Native.ValidText later ∧ ¬ FunctionBindings.Native.ValidText later ∧
    ¬ Native.FormalType (arg 4106) ∧ ¬ Native.SignatureType (proc 4098) ∧
    ¬ Native.MetadataType (table 4098 4106) ∧
    ∀ state : Compose.ParserState, state.procedures = table 4098 4106 →
      ¬ Compose.FunctionDeclarationNative.StateRecord state := by
  have size := later_sample.size
  have old : ¬ Native.ValidText later := fun h => by have := h.2; omega
  have formal : ¬ Native.FormalType (arg 4106) := fun h => (by decide : ¬ 4106 ≤ 4097) h.1
  have sig : ¬ Native.SignatureType (proc 4098) := fun h => (by decide : ¬ 4098 ≤ 4097) h.1
  have bad : ¬ Native.MetadataType (table 4098 4106) :=
    fun h => formal (h.2.2.1 (arg 4106) (by simp [table]))
  refine ⟨old, old, formal, sig, bad, ?_⟩
  intro state eq h
  exact bad (eq ▸ h.procedures)

end Silver.PositionSamples
