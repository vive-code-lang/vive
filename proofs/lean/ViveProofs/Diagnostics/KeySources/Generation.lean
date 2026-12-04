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

private abbrev State (lib : Program) := MProd (List Proc) (List (Template lib))

private def Produced {lib} (rs : List Record) (name : Naming) (helper : String → String)
    (x : Request) (before : State lib) (out : ForInStep (State lib)) :=
  ∃ d notes, Derived lib rs name helper x d ∧ out = .yield ⟨d :: before.1,notes⟩

private theorem scan {step : Request → State lib → Result (ForInStep (State lib))}
    (run : forIn (xs : List Request) init step = .ok out)
    (each : ∀ x v y, step x v = .ok y → Produced rs name h x v y) :
    ∃ made, Ordered lib rs name h xs made ∧ out.1 = made.reverse ++ init.1 := by
  induction xs generalizing init with
  | nil => cases Except.ok.inj run; exact ⟨[],.nil,rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,one,rest⟩ := Result.bind_ok run
    obtain ⟨d,notes,from_,rfl⟩ := each _ _ _ one
    obtain ⟨later,order,eq⟩ := ih rest
    exact ⟨d :: later,.cons from_ order,by simpa using eq⟩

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
    | cases Except.ok.inj read; exact .integer _ _
    | cases Except.ok.inj read; exact .record _ _ _ (by assumption)
    | obtain ⟨_,_,read⟩ := Result.bind_ok read
    | split at read
    | contradiction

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
  obtain ⟨⟨methods,notes⟩,walk,done⟩ := Result.bind_ok run
  have order := scan (rs := records) (name := name) (h := symbols) walk (by
    rintro ⟨k,ty⟩ ⟨prior,helpers⟩ y one
    obtain ⟨⟨d,_⟩,recipe,one⟩ := Result.bind_ok one
    obtain ⟨_,_,one⟩ := Result.bind_ok one
    cases Except.ok.inj one
    exact ⟨_,_,derived recipe,rfl⟩)
  obtain ⟨made,exact_,eq⟩ := order
  refine ⟨lib,read,made,notes,exact_,?_⟩
  cases Except.ok.inj done
  change methods = made.reverse ++ [] at eq
  rw [eq]
  simp [helper]

end ViveProofs.Diagnostics.KeySources
