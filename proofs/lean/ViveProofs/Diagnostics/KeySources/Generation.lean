-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Recipe

/-! Requested workers retain their input order. Every appended helper identifies its library declaration. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

open Keys

inductive Ordered (lib : Program) (rs : List Record) (name : Naming) (helper : String → String) :
    List Request → List Proc → Prop where
  | nil : Ordered lib rs name helper [] []
  | cons (one : Derived lib rs name helper x y) (later : Ordered lib rs name helper xs ys) :
      Ordered lib rs name helper (x :: xs) (y :: ys)

theorem Ordered.size (order : Ordered lib rs name h xs ys) : ys.length = xs.length := by
  induction order <;> simp [*]

theorem Ordered.item {i : Nat} (order : Ordered lib rs name h xs ys) (hit : ys[i]? = some d) :
    ∃ request, xs[i]? = some request ∧ Derived lib rs name h request d := by
  induction order generalizing i with
  | nil => simp at hit
  | cons one rest ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,one⟩
    | succ i => exact ih hit

def Built (lib : Program) (rs : List Record) (req : List Request) (name : Naming) (symbols : String → String)
    (out : List Proc) :=
  ∃ made : List Proc, ∃ notes : List (Template lib), Ordered lib rs name symbols req made ∧
    out = made ++ notes.map fun d => helper symbols d.val

theorem derived (read : Keys.derive lib records k t name h = .ok (d,needed)) : Derived lib records name h (k,t) d := by
  unfold Keys.derive at read
  dsimp only at read
  split at read
  · cases Except.ok.inj read
    exact .owned _ _ _ (by assumption)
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

private theorem ordered (xs : List Request) (rev : List Proc) (seen : List (Template lib))
    (run : generateWorkers lib rs name sym xs rev seen = .ok out) :
    ∃ made, ∃ notes : List (Template lib), Ordered lib rs name sym xs made ∧
      out = rev.reverse ++ made ++ notes.map (fun d => helper sym d.val) := by
  induction xs generalizing rev seen with
  | nil =>
    cases run
    exact ⟨[],seen,.nil,by simp [List.reverseAux_eq,helper]⟩
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    obtain ⟨⟨d,demands⟩,recipe,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨made,notes,order,last⟩ := ih _ _ run
    exact ⟨d::made,notes,.cons (derived recipe) order,by simpa using last⟩

theorem fromLibrary (run : generateFrom input records req name symbols = .ok out) :
    (req = [] ∧ out = []) ∨ ∃ lib, input.get = .ok lib ∧ Built lib records req name symbols out := by
  unfold generateFrom at run
  split at run
  · rename_i empty_
    cases Except.ok.inj run
    exact .inl ⟨by simpa using empty_,rfl⟩
  right
  simp only [pure_bind] at run
  obtain ⟨lib,read,run⟩ := Result.bind_ok run
  obtain ⟨made,notes,order,last⟩ := ordered req [] [] run
  exact ⟨lib,read,made,notes,order,last⟩

end ViveProofs.Diagnostics.KeySources
