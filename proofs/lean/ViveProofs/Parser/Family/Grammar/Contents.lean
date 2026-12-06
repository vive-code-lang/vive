-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Static
import ViveProofs.Parser.Family.Grammar.Counted

/-! Split a bare static header at the two table delimiters.
    The optional final comma belongs to the payload when the
    production reader accepts its surrounding line breaks. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form

def leading := literal "static" ⋅ literal "for" ⋅ ref "family-parameters" ⋅ literal "in"

def bareTable := literal "[" ⋅ optional contents ⋅ literal "]"

def bare := leading ⋅ bareTable

private theorem ending (stop : Separator lines scalar s false t) :
    ∃ u, Syntax g (optional (literal ",")) s u ∧ Syntax g (literal "]") u t := by
  unfold Separator at stop
  split at stop
  · rename_i right
    rw [←stop.2]
    exact ⟨_,.absent,.literal right⟩
  · split at stop <;> try cases stop.1
    obtain ⟨comma,end_⟩ := stop
    split at end_
    · rename_i trailing
      have right := eq_of_beq (Bool.and_eq_true_iff.mp trailing).2
      rw [←end_.2]
      exact ⟨_,(Syntax.literal comma).present,.literal right⟩
    · cases end_.1

private theorem extracted (valid : StaticSchema g) (src : Input s) (h : Literal tuple n s rows t)
    (positive : 0 < n) : Syntax g bareTable s t := by
  obtain ⟨left,found⟩ := h
  split at found
  · rename_i right
    rw [←found.2]
    exact (Syntax.literal left).seq (Syntax.absent.seq (Syntax.literal right))
  · obtain ⟨_,vals,tail⟩ := items valid src.advance found positive
    obtain ⟨_,comma,delim⟩ := ending (g:=g) tail
    exact (Syntax.literal left).seq ((vals.seq comma).present.seq delim)

theorem pieces (valid : StaticSchema g) (src : Input s) (h : Header none s f t) :
    Syntax g bare s t ∨ (NoOpening t → NoOpening s) := by
  have size := h.names.2
  obtain ⟨a,b,tuple,_,v,op,params,mark,table_⟩ := h
  rcases table_ with counted | ⟨_,lit | ⟨_,bad,_⟩⟩
  · right
    intro tail
    have rest := (NoOpening.count counted tail).head (by simp [mark])
    have names := NoOpening.params params (src.plain.advance.advance.span op.span) rest
    exact ((NoOpening.probe op (by decide) names).head (by simp [b])).head (by simp [a])
  · have ns := binder valid.toSchema src.plain.advance.advance op params
    have start : Syntax g leading s (advance v) := (Syntax.literal a).seq ((Syntax.literal b).seq (ns.seq (Syntax.literal mark)))
    left
    exact start.seq (extracted valid ((src.advance.advance.span op.span).span params.span.1).advance lit size)
  · cases bad

end Form

end ViveProofs.Parser.Family
