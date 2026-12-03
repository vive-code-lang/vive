-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Syntax

/-! Parser cursors fall back to the array's final token. A grammar that
omits the sentinel from its terminals consumes a segment strictly
before that token. Observing EOF after the read therefore identifies
the entire original body and its exact ending index. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token)
open Grammar (Rule Rules Derives)
open Grammar.Lexical (vocabulary)

structure Terminated (ts : Array Token) : Prop where
  back : ts.back?.map (·.text) = some "<eof>"
  index : ∀ {i : Nat} {tok}, ts[i]? = some tok → (tok.text = "<eof>" ↔ i+1 = ts.size)

theorem Terminated.nonempty (h : Terminated ts) : 0 < ts.size := by
  by_cases live : ts.size > 0
  · exact live
  · have back := h.back
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_none (show ts.size ≤ ts.size-1 by omega)] at back
    cases back

private theorem integer_eof : Grammar.Lexical.integer "<eof>" = false := by
  open Grammar.Lexical in
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨n,h⟩ := (integer_iff _).mp ok
  have digit {d : Nat} : ¬ DigitAt "<eof>" false 0 d := by
    rintro ⟨inside,eq⟩
    have bad : digitValue false ("<eof>".getUtf8Byte 0 inside) = none := by rfl
    rw [bad] at eq
    cases eq
  have hex {d : Nat} : ¬ DigitAt "<eof>" true 2 d := by
    rintro ⟨inside,eq⟩
    have bad : digitValue true ("<eof>".getUtf8Byte 2 inside) = none := by rfl
    rw [bad] at eq
    cases eq
  unfold Integer at h
  split at h
  · cases h <;> exact hex (by assumption)
  · cases h <;> exact digit (by assumption)

private theorem lexical_eof (valid : vocabulary.token k t) : t.text ≠ "<eof>" := by
  intro same
  unfold vocabulary at valid
  simp only [same] at valid
  split at valid
  · exact (by decide : ¬Vive.Surface.validName "<eof>") valid
  · rw [integer_eof] at valid; cases valid
  · exact (by decide : ¬Grammar.Lexical.floating "<eof>") valid
  · exact (by decide : ¬Grammar.Lexical.stringLiteral "<eof>") valid
  · exact (by decide : ¬Grammar.ByteLiterals.byteString "<eof>") valid
  · exact (by decide : ¬Grammar.Lexical.physicalName "<eof>") valid
  · contradiction

private def skips : Rule → Bool
  | .literal w => w != "<eof>"
  | .seq a b | .alt a b => skips a && skips b
  | .many a | .optional a => skips a
  | _ => true

/-- The sentinel is absent from the literal terminals of the source grammar. -/
def excludesSentinel (g : Rules) := g.all (fun p => skips p.2)

private theorem excludes_rule (absent : excludesSentinel g) (hit : g.lookup name = some r) : skips r := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  exact List.all_eq_true.mp absent (name,r) (by simp [eq])

private def Clean (xs : List Token) := ∀ tok ∈ xs, tok.text ≠ "<eof>"

private theorem excludes (d : Derives g vocabulary r xs) (safe : excludesSentinel g) (no : skips r) :
    Clean xs := by
  induction d with
  | literal mark =>
    have eq := beq_iff_eq.mp mark
    simpa [Clean,skips,eq] using no
  | token valid => simpa [Clean] using lexical_eof valid
  | ref hit _ ih => exact ih (excludes_rule safe hit)
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp no).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp no).2
  | absent | nil => simp [Clean]
  | present _ ih => exact ih no
  | seq _ _ l r =>
    exact List.forall_mem_append.mpr ⟨l (Bool.and_eq_true_iff.mp no).1,r (Bool.and_eq_true_iff.mp no).2⟩
  | more _ _ l r => exact List.forall_mem_append.mpr ⟨l no,r no⟩

private theorem before_end (h : Segment ts i xs j) (clean : Clean xs)
    (marked : Terminated ts) (pos : i < ts.size) : j < ts.size := by
  induction h with
  | nil => exact pos
  | @next i xs j tail ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp clean
    have inside : i+1 ≠ ts.size := by
      intro last
      exact head (by simpa [pos] using (marked.index (Array.getElem?_eq_getElem pos)).mpr last)
    exact ih rest (by omega)

theorem closed_segment (h : Syntax g (.ref name) s t) (safe : excludesSentinel g)
    (zero : s.pos = 0) (eof : (token t).text = "<eof>") (marked : Terminated s.tokens) :
    t.pos + 1 = s.tokens.size ∧ Derives g vocabulary (.ref name) s.tokens.toList.dropLast := by
  obtain ⟨same,_,segment,derives⟩ := h
  have limit := marked.nonempty
  have pos := before_end segment (excludes derives safe rfl) marked (by omega)
  have at_ : s.tokens[t.pos]? = some (token t) := by simp [token,same,pos]
  have last := (marked.index at_).mp eof
  rw [segment.slice (Nat.le_of_lt pos)] at derives
  exact ⟨last,by simpa [List.dropLast_eq_take,zero,← last] using derives⟩

end ViveProofs.Parser.Declarations
