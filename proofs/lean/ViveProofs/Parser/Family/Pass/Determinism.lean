-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Pass.Document

/-! Two complete accounts of the same masked file agree on their
    events, including the exact instantiated declarations. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies StaticBlock)
open Vive.Surface.Frame.FamilyPass
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Core.Result (bind_ok)

namespace Pass

private theorem same_cause (h : Step path lines mask fs s e t) (k : Step path lines mask fs s e' t')
    (live : s.pos < lines.size) : e.cause = e'.cause := by
  have lookup {x y} (a : Lookup.Expansion (Lookup.block path lines s.pos) x)
      (b : Lookup.Expansion (Lookup.block path lines s.pos) y) : x = y := by
    have p := (Lookup.expand_iff (out:=x.toArray)).mpr a
    have q := (Lookup.expand_iff (out:=y.toArray)).mpr b
    exact congrArg Array.toList (Except.ok.inj (p.symm.trans q))
  have named {x y} (a : Declared.Document (Declared.UseSpec fs false) path (Vive.Surface.Frame.FamilyBody.group lines s.pos).2 (s.pos+1) x)
      (b : Declared.Document (Declared.UseSpec fs false) path (Vive.Surface.Frame.FamilyBody.group lines s.pos).2 (s.pos+1) y) : x = y :=
    Except.ok.inj ((Declared.application_iff.mpr a).symm.trans (Declared.application_iff.mpr b))
  have select {x y p q} (a : Iteration path lines (masked mask) s x p) (b : Iteration path lines (masked mask) s y q) :
      (x,p) = (y,q) :=
    Except.ok.inj (((iteration_iff live).mpr a).symm.trans ((iteration_iff live).mpr b))
  have exclusive {α : Type} (p : α → Prop) {x y : α} (off : ¬p x) (on : p y) (eq : x = y) : False :=
    off (eq.symm ▸ on)
  cases h <;> cases k <;> try {rfl}
  case selection.instances | instances.selection =>
    cases congrArg Prod.snd (select ‹Iteration _ _ _ _ _ none› ‹Iteration _ _ _ _ _ (some _)›)
  case instance_.repeated | repeated.instance_ =>
    exfalso
    exact exclusive Composed.Loops (by assumption) (by assumption) (named (by assumption) (by assumption))
  all_goals simp_all only [reduceCtorEq] <;> congr 1
  all_goals first | apply lookup <;> assumption | apply named <;> assumption |
    exact congrArg Prod.fst (select (by assumption) (by assumption))

theorem Step.unique {hidden : Std.HashSet Nat} (ok : Collection.Mask hidden mask)
    (live : s.pos < lines.size) (h : Step path lines mask fs s e t) (k : Step path lines mask fs s z u) :
    e = z ∧ t = u := by
  have made := Except.ok.inj ((h.run ok live).symm.trans (k.run ok live))
  subst u
  have cause := same_cause h k live
  have pos := h.span.1.trans k.span.1.symm
  have stop := h.span.2.trans k.span.2.symm
  have rows : e.rows = z.rows := by simpa using h.written.symm.trans k.written
  cases e; cases z
  cases cause; cases pos; cases stop; cases rows
  exact ⟨rfl,rfl⟩

theorem Walk.unique (ok : Collection.Mask hidden mask) (h : Walk path lines mask fs s es t)
    (k : Walk path lines mask fs s zs u) (same : t.pos = u.pos) : es = zs ∧ t = u := by
  induction h generalizing zs u with
  | here =>
    cases k with
    | here => exact ⟨rfl,rfl⟩
    | next l h k => have := h.forward l; have := k.forward; omega
  | next l a b ih =>
    cases k with
    | here => have := a.forward l; have := b.forward; omega
    | next _ c d =>
      obtain ⟨rfl,rfl⟩ := Step.unique ok l a c
      obtain ⟨rfl,rfl⟩ := ih d same
      exact ⟨rfl,rfl⟩

theorem Document.unique (h : Document path text deps a left es last codes) (k : Document path text deps b right ds final codes) :
    a = b ∧ left = right ∧ es = ds ∧ last = final := by
  have eq := Except.ok.inj (h.prepare.symm.trans k.prepare)
  have input := (CoreSyntax.Comments.rows_iff.mpr h.input).symm.trans (CoreSyntax.Comments.rows_iff.mpr k.input)
  subst b; subst right
  exact ⟨rfl,rfl,Walk.unique (fun _ => CoreSyntax.Comments.template_mask) h.walk k.walk (h.eof.trans k.eof.symm)⟩

end Pass

end ViveProofs.Parser.Family
