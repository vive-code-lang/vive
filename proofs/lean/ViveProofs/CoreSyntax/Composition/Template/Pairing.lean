-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Symbols

/-! One parse tree simultaneously derives a symbolic span on its
    original words and a concrete storage span on the exact words
    rendered for a row of the family. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Grammar (Rules Rule Derives Vocabulary)

def together (v w : Vocabulary String) : Vocabulary (String × String) where
  literal k p := v.literal k p.1 && w.literal k p.2
  token k p := v.token k p.1 && w.token k p.2

open Grammar (Tree consume check)

private theorem project (h : Derives g (together v w) r ps) :
    ∃ t, (∀ zs, consume g v t r (ps.map Prod.fst ++ zs) = some zs) ∧
      (∀ zs, consume g w t r (ps.map Prod.snd ++ zs) = some zs) := by
  induction h with
  | literal hit | token hit =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨.leaf,by simp [consume,x,y]⟩
  | ref hit _ ih =>
    obtain ⟨t,a,b⟩ := ih
    exact ⟨.ref t,by simp [consume,hit,a,b]⟩
  | left _ ih =>
    obtain ⟨t,ok⟩ := ih
    exact ⟨.left t,ok⟩
  | right _ ih =>
    obtain ⟨t,ok⟩ := ih
    exact ⟨.right t,ok⟩
  | nil | absent => exact ⟨.empty,fun _ => rfl,fun _ => rfl⟩
  | present _ ih =>
    obtain ⟨t,ok⟩ := ih
    exact ⟨.some t,ok⟩
  | seq _ _ first second =>
    obtain ⟨t,a,b⟩ := first
    obtain ⟨u,c,d⟩ := second
    exact ⟨.seq t u,by simp [consume,List.append_assoc,a,b,c,d]⟩
  | more _ _ first second =>
    obtain ⟨t,a,b⟩ := first
    obtain ⟨u,c,d⟩ := second
    exact ⟨.more t u,by simp [consume,List.append_assoc,a,b,c,d]⟩

def Paired (cg : Rules) (v : Vocabulary String) (r : Rule) (xs ys : List String) :=
  xs.length = ys.length ∧ Derives cg (together v Ebnf.vocabulary) r (xs.zip ys)

instance : Decidable (Paired cg v r xs ys) := by unfold Paired; infer_instance

theorem Paired.tree (h : Paired cg v r xs ys) :
    ∃ t, Grammar.check cg v r xs t ∧ Grammar.check cg Ebnf.vocabulary r ys t := by
  have size := h.1
  obtain ⟨t,a,b⟩ := project h.2
  rw [List.map_fst_zip (by omega)] at a
  rw [List.map_snd_zip (by omega)] at b
  have x : consume cg v t r xs = some [] := by simpa using a []
  have y : consume cg Ebnf.vocabulary t r ys = some [] := by simpa using b []
  exact ⟨t,by simp [Grammar.check,x,y]⟩

theorem Paired.sides (h : Paired cg v r xs ys) : Derives cg v r xs ∧ Ebnf.Accepts cg r ys := by
  obtain ⟨_,a,b⟩ := h.tree
  exact ⟨Grammar.check_sound a,Grammar.check_sound b⟩

end ViveProofs.CoreSyntax.Composition.Template
