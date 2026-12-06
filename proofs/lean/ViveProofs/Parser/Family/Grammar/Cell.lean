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
      | .inl id => (name valid ((input.advance.at_ rfl).name id)).left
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
    have key := (name valid (atom.name id)).seq (fields.grammar input.plain.advance)
    exact (reference valid (input.advance.span fields.span) key member).grant (valid.cells _ _ (by simp [values]))
  next =>
    rw [←h.2.2]
    rcases atom.number h.1 with n | f
    · exact (Syntax.lexical n).grant (valid.cells _ _ (by simp [values]))
    · exact (Syntax.lexical f).grant (valid.cells _ _ (by simp [values]))

theorem series {P : Reading String}
    (render : ∀ {s w t}, Input s → P s w t → Syntax g rule s t)
    (step : ∀ {s w t}, P s w t → Span s t ∧ s.pos < t.pos)
    (input : Input s) (h : Series P (Probe true ",") s xs t) :
    ∃ u, Syntax g rule s u ∧ Syntax g (many (.seq (literal ",") rule)) u t := by
  induction h with
  | last one end_ =>
    unfold Probe at end_
    split at end_
    · cases end_.1
    · rw [←end_.2]; exact ⟨_,render input one,.none⟩
  | next one more _ ih =>
    unfold Probe at more
    split at more
    next mark =>
      obtain ⟨_,rfl⟩ := more
      simp only [Bool.true_and,beq_iff_eq] at mark
      obtain ⟨_,first,rest⟩ := ih (input.span (step one).1).advance
      exact ⟨_,render input one,((Syntax.literal mark).seq first).more rest⟩
    next => cases more.1

private theorem argumentRow (valid : Schema g) (src : Input s) (h : Grouped "(" ")" Value s v t) :
    Syntax g item s t := by
  unfold Grouped at h
  split at h
  next op =>
    split at h
    next empty => exact False.elim ((by decide : "(" ≠ "[") empty.1)
    · obtain ⟨_,_,xs,close,_,rfl⟩ := h
      obtain ⟨_,first,tail⟩ := series (value valid) Value.span src.advance xs
      exact ((Syntax.literal op).seq ((first.seq tail).seq (Syntax.literal close))).grant
        (valid.forms _ (paren (sequence cell)) (by simp [named]))
  next => exact (value valid src h).grant (valid.forms _ cell (by simp [named]))

private theorem argument (valid : Schema g) (src : Input s) (h : Argument s v t) :
    Syntax g actual s t := by
  unfold Argument Grouped at h
  split at h
  next op =>
    apply Syntax.grant _ (valid.forms "template-argument" pack (by simp [named]))
    split at h
    next end_ =>
      rw [←h.2]
      exact (Syntax.literal op).seq (Syntax.absent.seq (Syntax.literal end_.2))
    next =>
      obtain ⟨_,_,xs,close,_,rfl⟩ := h
      obtain ⟨_,first,tail⟩ := series (argumentRow valid) (fun x => x.span Value.span) src.advance xs
      exact (Syntax.literal op).seq ((first.seq tail).present.seq (Syntax.literal close))
  next => exact (value valid src h).grant (valid.forms _ cell (by simp [named]))

private theorem later {P : Reading String}
    (render : ∀ {s w t}, Input s → P s w t → Syntax g rule s t)
    (step : ∀ {s w t}, P s w t → Span s t ∧ s.pos < t.pos)
    (input : Input s) (h : Entries P flag s xs t) (yes : flag = true) :
    Syntax g (many (.seq (literal ",") rule)) s t := by
  induction h with
  | nil => exact .none
  | cons mark x _ ih =>
    rw [yes] at mark
    obtain ⟨comma,rfl⟩ := mark
    exact ((Syntax.literal comma).seq (render input.advance x)).more (ih (input.advance.span (step x).1) rfl)

theorem filled (valid : Schema g) (input : Input s) (h : Cells false s xs t) (nonempty : xs ≠ []) :
    Syntax g (sequence cell) s t := by
  cases h with
  | nil => contradiction
  | cons mark x rest =>
    cases mark
    exact (value valid input x).seq (later (value valid) Value.span (input.span x.span.1) rest rfl)

theorem actuals (valid : Schema g) (input : Input s) (h : Actuals false s xs t) :
    Syntax g (optional (sequence actual)) s t := by
  cases h with
  | nil => exact .absent
  | cons mark x rest =>
    cases mark
    exact ((argument valid input x).seq
      (later (argument valid) Argument.progress (input.span x.progress.1) rest rfl)).present

end Form

end ViveProofs.Parser.Family
