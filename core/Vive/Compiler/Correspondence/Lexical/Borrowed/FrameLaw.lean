-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Locality
import Vive.Compiler.Correspondence.Lexical.Borrowed.Exchange

/-! The compiled worker preserves every byte outside its declared
    write footprint. Its result depends only on its declared readable
    bytes. Independent invocations can exchange their execution order
    while retaining both results and the complete final memory. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed
open Writes

def Formals.readOnly (ps : Formals) := ∀ n, Formal.view n .mutableBytes ∉ ps

private theorem noEdits {ps : Formals} (h : ps.readOnly) : ¬ footprint true ps xs r i := by
  induction ps generalizing xs with
  | nil => cases xs <;> simp [footprint]
  | cons f fs ih =>
    have tail : Formals.readOnly fs := fun n mem => h n (List.mem_cons_of_mem _ mem)
    rcases xs with _|⟨_|a,_⟩ <;> cases f <;> simp only [footprint] <;> first | exact not_false | exact ih tail | skip
    rintro (⟨allowed,_⟩|mem)
    · simp [grants,edit] at allowed
      cases allowed
      exact h _ (List.mem_cons_self ..)
    · exact ih tail mem

private theorem contained (fs : Formals) (xs : Actuals) :
    inside (footprint true fs xs) (footprint false fs xs) := by
  intro r i h
  induction fs generalizing xs with
  | nil => cases xs <;> cases h
  | cons f fs ih =>
    rcases xs with _|⟨_|a,_⟩ <;> cases f <;> first | contradiction | exact ih _ h | skip
    rcases h with ⟨_,ok⟩|next
    · exact .inl ⟨by simp [grants],ok⟩
    · exact .inr (ih _ next)

def separate (fs : Formals) (xs : Actuals) (gs : Formals) (ys : Actuals) :=
  apart (footprint false fs xs) (footprint true gs ys) ∧ apart (footprint false gs ys) (footprint true fs xs)

theorem separate.areas (h : separate fs xs gs ys) :
    Independent (footprint false fs xs) (footprint true fs xs) (footprint false gs ys) (footprint true gs ys) :=
  ⟨h.1,h.2,fun r i a => h.1 _ _ (contained _ _ r i a)⟩

theorem Program.exchange {p : Program} (left : p a = some l) (right : p b = some r)
    (sep : separate l.decl.params xs r.decl.params ys) :
    (∃ s, p.produces a xs m v s ∧ p.produces b ys s w final) ↔
      (∃ s, p.produces b ys m w s ∧ p.produces a xs s v final) := by
  constructor
  · rintro ⟨s,h,g⟩; exact Writes.exchange sep.areas (p.locality left h) (p.locality right g)
  · rintro ⟨s,g,h⟩; exact Writes.exchange sep.areas.symm (p.locality right g) (p.locality left h)

namespace Certificate
variable (c : Certificate p g name target denials)

def reads (args : Actuals) := footprint false c.entry.profile.params args
def writes (args : Actuals) := footprint true c.entry.profile.params args

theorem preserves (h : emits g c.entry.proc policy xs m value final) (outside : ¬c.writes xs r i) :
    byte final r i = byte m r i := (c.locality h).unchanged outside

theorem readOnly (h : emits g c.entry.proc policy xs m value final) (l : c.entry.profile.params.readOnly) : final = m :=
  ((c.locality h).readOnly (fun _ _ => noEdits l)).symm

private theorem another (same : agree (c.reads xs) m s) (h : ∃ final, emits g c.entry.proc policy xs m value final) :
    ∃ final, emits g c.entry.proc policy xs s value final := by
  obtain ⟨_,run⟩ := h
  obtain ⟨_,_,_,can⟩ := c.locality run
  exact ⟨_,can s same⟩

theorem noninterference (same : agree (c.reads xs) m s) :
    (∃ final, emits g c.entry.proc policy xs m value final) ↔ (∃ final, emits g c.entry.proc policy xs s value final) :=
  ⟨c.another same,c.another fun r i h => (same r i h).symm⟩

theorem exchange (d : Certificate p' g' name' target' denials') (sep : separate c.entry.profile.params xs d.entry.profile.params ys) :
    (∃ s, emits g c.entry.proc policy xs m v s ∧ emits g' d.entry.proc policy' ys s w final) ↔
      (∃ s, emits g' d.entry.proc policy' ys m w s ∧ emits g c.entry.proc policy xs s v final) := by
  constructor
  · rintro ⟨s,h,k⟩; exact Writes.exchange sep.areas (c.locality h) (d.locality k)
  · rintro ⟨s,k,h⟩; exact Writes.exchange sep.areas.symm (d.locality k) (c.locality h)

end Certificate
end Borrowed

end Vive.Compiler.Correspondence.Lexical
