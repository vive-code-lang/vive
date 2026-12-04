-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.State

/-! Bound slot bindings and copies through the actual two passes over callee locals. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

private structure Copied (s t : State) (a b : Bindings) (n : Nat) : Prop where
  change : Growth s t n n
  copies : b.copies.size ≤ a.copies.size + n

private theorem Copied.trans (x : Copied a b p q n) (y : Copied b c q r m) : Copied a c p r (n+m) :=
  ⟨x.change.plus y.change,by have := x.copies; have := y.copies; omega⟩

def valueSlot (arg : Formal × String) := if arg.1.byValue then 1 else 0

private theorem input (ok : bindFormal ln b arg s = .ok v t) : Copied s t b v (valueSlot arg) := by
  obtain ⟨f,a⟩ := arg
  unfold bindFormal at ok
  dsimp only at ok
  split at ok
  · rename_i word_
    have spend : valueSlot (f,a) = 1 := if_pos (Bool.and_eq_true_iff.mp word_).1
    rw [spend]
    obtain ⟨_,_,new,ok⟩ := ran ok
    obtain ⟨_,_,write,ok⟩ := ran ok
    obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj ok
    exact ⟨(word_growth new).plus (push_growth write),by simp⟩
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj ok
  exact ⟨.refl ..,Nat.le_add_right ..⟩

private def word (spec : String) := if scalar spec then 1 else 0
private def other (spec : String) := if scalar spec then 0 else 1

private theorem local_ (ok : bindLocal b spec s = .ok v t) : Copied s t b v (word spec) := by
  unfold bindLocal at ok
  dsimp only at ok
  split at ok
  · rename_i take
    rw [word,if_pos take]
    obtain ⟨_,_,new,ok⟩ := ran ok
    obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj ok
    exact ⟨(word_growth new).le (by omega) (by omega),by simp⟩
  rename_i skip
  rw [word,if_neg skip]
  simp only [pure_bind] at ok
  obtain ⟨_,_,new,ok⟩ := ran ok
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj ok
  exact ⟨fresh_growth new,Nat.le_refl _⟩

private theorem placed (ok : install map x s = .ok v t) : Growth s t (other x) 0 := by
  unfold install at ok
  cases h : scalar x <;> simp only [h,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] at ok
  · rw [other,h]; exact home_growth ok
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj ok
  exact .refl ..

private theorem copying {f : Bindings → α → Build Bindings} {xs : List α} (done : xs.foldlM f a s = .ok b t)
    (rate : α → Nat) (bounded : ∀ a x s b t, f a x s = .ok b t → Copied s t a b (rate x)) :
    Copied s t a b (weight rate xs) := by
  induction xs generalizing s a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj done
    exact ⟨.refl ..,Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨_,_,one,next⟩ := ran done
    exact (bounded _ _ _ _ _ one).trans (ih next)

theorem values_le (xs : List Formal) (ys : List String) :
    weight valueSlot (xs.zip ys) ≤ (xs.filter (·.byValue)).length := by
  induction xs generalizing ys with
  | nil => simp
  | cons f fs ih =>
    cases ys with
    | nil => simp
    | cons a as =>
      have t := ih as
      cases take : f.byValue <;> simp [List.filter_cons,take,valueSlot] <;> omega

private theorem all (xs : List String) : weight word xs + weight other xs = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases take : scalar x <;> simp [word,other,take] <;> omega

/-- Each by-value formal can consume one temporary and one copy row.
    A local is either a fresh word or a named home, values_le once. -/
theorem bound_arguments (root) (h : arguments ln d argv s = .ok b t) :
    Growth s t (slots d root) (slots d root) ∧ b.copies.size ≤ slots d root := by
  obtain ⟨_,_,args,more⟩ := ran h
  obtain ⟨_,_,rename_,more⟩ := ran more
  obtain ⟨_,_,put,eq⟩ := ran more
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj eq
  have inputs := copying args valueSlot (fun _ _ _ _ _ => input)
  have names := copying rename_ word (fun _ _ _ _ _ => local_)
  have installed := rows put other (fun _ => 0) (fun _ _ _ _ _ => placed)
  rw [tick_zero] at installed
  obtain ⟨⟨xs,ys⟩,zs⟩ := inputs.trans names
  obtain ⟨is,js⟩ := installed
  let ns := (splitLocals d).1
  let fs := d.procedure.get!.frame.formals
  have sum := all ns
  have homes_ := locals d
  have first := Nat.le_trans (values_le fs argv) (byValue d root)
  dsimp only [fs,ns] at *
  simp only [slots]
  simp only [Array.size_empty,Nat.zero_add] at zs
  exact ⟨⟨by omega,by omega⟩,by omega⟩

end ViveProofs.Cost.Inlining
