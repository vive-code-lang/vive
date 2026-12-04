-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Shapes
import ViveProofs.Parser.TypeSyntax

/-! A cell is a byte, number, or a possibly qualified symbol.
    A dotted segment is a nonreserved identifier. At either end
    of a code reference any valid symbol spelling is allowed. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (reserved validName)
open Grammar (Rule)
open Grammar.Rule (ref literal many optional)

namespace Form

private theorem name (valid : Schema g) (id : Vive.Identifier.valid (token s).text) : Syntax g word s (advance s) := by
  by_cases kw : reserved (token s).text
  · have form : Syntax g (ref "reserved-word") s (advance s) :=
      ⟨rfl,_,.next .nil,(valid.keywords.reserved_iff _).mpr kw⟩
    exact form.grant (valid.cells _ _ (by simp [values]))
  · have form : Syntax g ident s (advance s) := Syntax.ident (by simp [validName,id,kw])
    exact form.grant (valid.cells _ _ (by simp [values]))

private theorem selections (h : Indices stem s v t) (valid : Schema g) (input : Input s) :
    Syntax g (many selection) s t := by
  induction h with
  | done last =>
    simp [IndexStep] at last
    obtain ⟨_,_,rfl⟩ := last
    exact .none
  | more next _ ih =>
    simp [IndexStep] at next
    obtain ⟨mark,index,close,_,fields,_⟩ := next
    have pos : Syntax g (.alt word (.token "INT")) _ _ :=
      match index with
      | .inl id => (name valid id).left
      | .inr n => by apply Syntax.right; exact Syntax.lexical n
    have start := input.advance.advance.advance
    exact ((Syntax.literal mark).seq (pos.seq ((Syntax.literal close).seq
      (fields.grammar start.plain)))).more (ih (start.span fields.span))

private theorem reference (valid : Schema g) (input : Input u) (stem : Syntax g symbol s u) (q : Qualified key u v t) :
    Syntax g (ref "family-symbol") s t := by
  unfold Qualified at q
  split at q
  next mark =>
    obtain ⟨colon,member,_,rfl⟩ := q
    rcases member with star | id
    · have form := stem.seq ((Syntax.literal mark).seq ((Syntax.literal colon).seq (Syntax.literal star)))
      exact form.grant (valid.cells _ (qualified (literal "*")) (by simp [values]))
    · have form := stem.seq ((Syntax.literal mark).seq ((Syntax.literal colon).seq (name valid id)))
      exact form.grant (valid.cells _ (qualified word) (by simp [values]))
  next =>
    exact (stem.seq (selections q valid input)).grant (valid.cells _ _ (by simp [values]))

theorem value (valid : Schema g) (input : Input s) (h : Value s v t) : Syntax g cell s t := by
  have atom := input.at_ (t:=s) rfl
  simp only [Value] at h
  split at h
  · rw [←h.2.2]
    exact (Syntax.lexical (atom.bytes h.1)).grant (valid.cells _ _ (by simp [values]))
  split at h
  next id =>
    obtain ⟨xs,u,fields,member⟩ := h
    have key := (name valid id).seq (fields.grammar input.plain.advance)
    exact (reference valid (input.advance.span fields.span) key member).grant (valid.cells _ _ (by simp [values]))
  next =>
    rw [←h.2.2]
    rcases atom.number h.1 with n | f
    · exact (Syntax.lexical n).grant (valid.cells _ _ (by simp [values]))
    · exact (Syntax.lexical f).grant (valid.cells _ _ (by simp [values]))

private theorem later (valid : Schema g) (input : Input s) (h : Cells flag s xs t) (yes : flag = true) :
    Syntax g (many (.seq (literal ",") cell)) s t := by
  induction h with
  | nil => exact .none
  | cons mark item _ ih =>
    rw [yes] at mark
    obtain ⟨comma,rfl⟩ := mark
    exact ((Syntax.literal comma).seq (value valid input.advance item)).more (ih (input.advance.span item.span.1) rfl)

theorem filled (valid : Schema g) (input : Input s) (h : Cells false s xs t) (nonempty : xs ≠ []) :
    Syntax g (sequence cell) s t := by
  cases h with
  | nil => contradiction
  | cons mark item rest =>
    cases mark
    exact (value valid input item).seq (later valid (input.span item.span.1) rest rfl)

theorem actuals (valid : Schema g) (input : Input s) (h : Cells false s xs t) :
    Syntax g (optional (sequence cell)) s t := by
  by_cases empty : xs = []
  · subst xs; cases h; exact .absent
  · exact (filled valid input h empty).present

end Form

end ViveProofs.Parser.Family
