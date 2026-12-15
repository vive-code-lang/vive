-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Recipe

/-! Each request produces one worker in input order. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

open Keys

inductive Ordered (lib : Program) (rs : List Record) (name : Naming) :
    List Request → List Proc → Prop where
  | nil : Ordered lib rs name [] []
  | cons (one : Derived lib rs name x y) (later : Ordered lib rs name xs ys) :
      Ordered lib rs name (x :: xs) (y :: ys)

theorem Ordered.size (order : Ordered lib rs name xs ys) : ys.length = xs.length := by
  induction order <;> simp [*]

theorem Ordered.item {i : Nat} (order : Ordered lib rs name xs ys) (hit : ys[i]? = some d) :
    ∃ request, xs[i]? = some request ∧ Derived lib rs name request d := by
  induction order generalizing i with
  | nil => simp at hit
  | cons one rest ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,one⟩
    | succ i => exact ih hit

theorem derived (read : Keys.derive lib records k t name = .ok d) : Derived (supplied lib) records name (k,t) d := by
  unfold Keys.derive at read
  dsimp only at read
  split at read
  · cases Except.ok.inj read
    exact .owned _ _ _ (by assumption)
  split at read
  · rename_i eq
    cases eq_of_beq eq
    cases Except.ok.inj read
    exact .pipeline t
  repeat' first
    | (obtain ⟨_,recipe,ok⟩ := Result.bind_ok read
       have src := chosen recipe
       cases Except.ok.inj ok
       exact .template _ _ src)
    | cases Except.ok.inj read; exact .integer _ _ (by assumption)
    | cases Except.ok.inj read; exact .record _ _ _ (by assumption)
    | obtain ⟨_,_,read⟩ := Result.bind_ok read
    | split at read
    | contradiction

theorem fromLibrary (run : generateFrom input records req name = .ok out) :
    Ordered (supplied input) records name req out := by
  unfold generateFrom at run
  induction req generalizing out with
  | nil => cases run; exact .nil
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    rw [List.mapM_cons] at run
    obtain ⟨_,one,rest⟩ := Result.bind_ok run
    obtain ⟨_,later,done⟩ := Result.bind_ok rest
    cases Except.ok.inj done
    exact .cons (derived one) (ih later)

end ViveProofs.Diagnostics.KeySources
