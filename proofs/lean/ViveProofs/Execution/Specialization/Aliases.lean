-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Working.Bindings
import Vive.Core.Check.PlaceOperands
import ViveProofs.Execution.Specialization.Scope

/-! A private input or staged result retains its public binding. The parenthesized physical bindings are outside field-path syntax. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open ValueInputs
variable {d : Proc}

abbrev Aliases := Working.Registered

theorem private_path {name : String} (h : name.toList.head? = some '(') : FieldProjection.path? name = none := by
  obtain ⟨xs,eq⟩ := List.head?_eq_some_iff.mp h
  have first : name.get 0 = '(' := by
    rw [show name = String.mk ('(' :: xs) from congrArg String.mk eq]
    rfl
  simp [FieldProjection.path?,Vive.Identifier.prefixEnd?,guard,String.front,first,show '('.isAlpha = false from rfl]

def Whole (d : Proc) (name : String) := FieldProjection.path? name = none ∨ d.slots.any (·.name == name)

theorem Whole.declared (known : name ∈ d.slots.map (·.name)) : Whole d name := by
  obtain ⟨s,mem,eq⟩ := List.mem_map.mp known
  exact .inr (List.any_eq_true.mpr ⟨s,mem,beq_iff_eq.mpr eq⟩)

private theorem Whole.formalName (mem : x ∈ d.args) : Whole d (formalName d.valueInputs d.stagedResults x.name) := by
  unfold ValueInputs.formalName
  split
  · exact .inl (private_path rfl)
  split
  · exact .inl (private_path rfl)
  exact declared (List.mem_map_of_mem (List.mem_append_left _ mem))

private theorem working {n : String} (use : workingName? values staged name = some n) : n ∈ values ++ staged := by
  unfold workingName? at use
  cases src : values.find? _ <;> rw [src] at use
  · exact List.mem_append_right _ (List.mem_of_find?_eq_some use)
  cases Option.some.inj use
  exact List.mem_append_left _ (List.mem_of_find?_eq_some src)

private theorem Whole.local_ (alias_ : Aliases d) (mem : x ∈ d.locals) :
    Whole d ((workingName? d.valueInputs d.stagedResults x.name).getD x.name) := by
  cases key : workingName? d.valueInputs d.stagedResults x.name
  · exact declared (List.mem_map_of_mem (List.mem_append_right _ mem))
  apply declared
  simp only [Proc.slots,List.map_append]
  exact List.mem_append_left _ (alias_ (working key))

theorem Visible.whole (h : Visible d n) (alias_ : Aliases d) : Whole d n := by
  rcases List.mem_append.mp (visible_iff.mp h) with formal|other
  · obtain ⟨s,mem,eq⟩ := List.mem_map.mp formal
    cases (Prod.mk.inj eq).1
    exact Whole.formalName mem
  obtain ⟨s,mem,eq⟩ := List.mem_map.mp other
  cases (Prod.mk.inj eq).1
  exact Whole.local_ alias_ mem

theorem Whole.actual (h : Whole d token) :
    PlaceOperands.actual rs d line b token none snap = .ok (b,token) := by
  simp only [PlaceOperands.actual,Option.any_none,Bool.false_eq_true,↓reduceIte,pure_bind]
  unfold PlaceOperands.fieldActual
  split <;> try rfl
  rename_i n fields hit
  obtain ⟨_,got,ok⟩ := Option.bind_eq_some.mp hit
  rcases h with miss|already
  · rw [miss] at got; contradiction
  have declared : (FieldProjection.declaredSlot? d token).isSome := by
    rw [FieldProjection.declaredSlot?_eq,List.find?_isSome]
    exact List.any_eq_true.mp already
  simp [declared,guard] at ok
  contradiction

end ViveProofs.Execution.Specialization
