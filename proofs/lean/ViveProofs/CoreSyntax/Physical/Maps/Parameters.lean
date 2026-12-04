-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Sets

/-! A parameter names the first corresponding layout set and
    introduces a fresh name distinct from every fixed byte layout. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (ByteLayout LayoutSet)
open Vive.Core.LayoutFamily (Choice Assignments)
open Header (Name)

abbrev Param := String × LayoutSet

def First (sets : List LayoutSet) (n : String) (s : LayoutSet) :=
  s.name = n ∧ ∃ before after, sets = before ++ s::after ∧ ∀ t ∈ before, t.name ≠ n

theorem first_iff (sets : List LayoutSet) : sets.find? (·.name == n) = some s ↔ First sets n s := by
  rw [List.find?_eq_some_iff_append]
  simp [First]

theorem First.mem (h : First sets n s) : s ∈ sets := List.mem_of_find?_eq_some ((first_iff _).mpr h)

def variable_ (n : String) := ∀ l : ByteLayout, n ≠ l.spelling

theorem variable_iff : (ByteLayout.parse s).isOk = false ↔ variable_ s := by
  constructor
  · intro h l eq
    rw [Bytes.layout_iff.mpr eq] at h
    cases h
  · intro h
    cases found : ByteLayout.parse s with
    | ok val => exact (h val (Bytes.layout_iff.mp found)).elim
    | error _ => rfl

def Plain (s : String) := ':' ∉ s.toList

def Parameter (sets : List LayoutSet) (seen : List String) (text : String) (p : Param) :=
  text = joined p.1 p.2.name ∧ Plain p.2.name ∧ Name p.1 ∧ p.1 ∉ seen ∧
    variable_ p.1 ∧ First sets p.2.name p.2

def append (vs : List Choice) (p : Param) :=
  vs.flatMap fun chosen => p.2.layouts.map fun l => (p.1,l)::chosen

def bindParam (s : Assignments) (p : Param) : Assignments := ⟨append s.variants p,p.1::s.bound⟩

def Step (sets : List LayoutSet) (s : Assignments) (word : String) (out : Assignments) :=
  (Plain word ∧ out = s) ∨ ∃ p, Parameter sets s.bound word p ∧ out = bindParam s p

theorem Plain.spelling (h : Plain word) : word.splitOn ":" = [word] :=
  (Text.splitOn_one _ ':').mpr ⟨rfl,h⟩

theorem Parameter.parts (p : Parameter sets bound word v) : word.splitOn ":" = [v.1,v.2.name] :=
  colon_iff.mpr ⟨p.1,noColon p.2.2.1,p.2.1⟩

end ViveProofs.CoreSyntax.Physical.Maps
