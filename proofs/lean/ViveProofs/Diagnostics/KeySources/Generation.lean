-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Recipe

/-! Each request produces one worker in input order. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

open Keys

inductive Ordered (rs : List Record) (name : Naming) :
    List Request → List Proc → Prop where
  | nil : Ordered rs name [] []
  | cons (one : Derived rs name x y) (later : Ordered rs name xs ys) :
      Ordered rs name (x :: xs) (y :: ys)

theorem Ordered.size (order : Ordered rs name xs ys) : ys.length = xs.length := by
  induction order <;> simp [*]

theorem Ordered.item {i : Nat} (order : Ordered rs name xs ys) (hit : ys[i]? = some d) :
    ∃ request, xs[i]? = some request ∧ Derived rs name request d := by
  induction order generalizing i with
  | nil => simp at hit
  | cons one rest ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,one⟩
    | succ i => exact ih hit

theorem Ordered.member (built : Ordered records name requests out) (mem : q ∈ out) :
    ∃ request ∈ requests, Derived records name request q := by
  obtain ⟨pc,found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨req,source,recipe⟩ := built.item found
  exact ⟨req,List.mem_of_getElem? source,recipe⟩

theorem derived (read : Keys.derive records k t name = .ok d) : Derived records name (k,t) d := by
  unfold Keys.derive at read
  dsimp only at read
  split at read
  · split at read
    · rename_i eq
      cases eq_of_beq eq
      cases Except.ok.inj read
      exact .pipeline t
    cases Except.ok.inj read
    exact .owned _ _ _ (by assumption)
  repeat' first
    | cases Except.ok.inj read; exact .integer _ _ (by assumption)
    | cases Except.ok.inj read; exact .record _ _ _ (by assumption)
    | (have owner : t = .owner := eq_of_beq (by assumption)
       subst t
       cases Except.ok.inj read
       exact .owner k)
    | obtain ⟨_,_,read⟩ := Result.bind_ok read
    | split at read
    | contradiction

theorem generated (run : Keys.generate records req name = .ok out) :
    Ordered records name req out := by
  unfold Keys.generate at run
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
