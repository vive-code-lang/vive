-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Working.Bindings
import Vive.Core.Check.PlaceOperands
import ViveProofs.Execution.Specialization.Scope
import ViveProofs.Grammar.Operands
import ViveProofs.Text.Split

/-! A private input or staged result retains its public binding. The parenthesized physical bindings are outside field-path syntax. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open ValueInputs
variable {d : Proc}

abbrev Aliases := Working.Registered

private theorem initial {name : String} (h : name.toList.head? = some '(') : name.front = '(' := by
  obtain ⟨xs,eq⟩ := List.head?_eq_some_iff.mp h
  rw [show name = String.mk ('(' :: xs) from congrArg String.mk eq]
  rfl

private theorem invalid {name : String} (h : name.toList.head? = some '(') : Vive.Identifier.valid name true = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have first := ((Grammar.Lexical.name_iff _ _).mp valid).initial
  rw [initial h] at first
  exact (show ¬ Grammar.Lexical.Initial '(' by unfold Grammar.Lexical.Initial; decide) first

private theorem prefix_ {name : String} (h : name.toList.head? = some '(') :
    (name.splitOn ".").head!.toList.head? = some '(' := by
  have eq : (name.splitOn ".").head! = String.mk (name.toList.takeWhile (· != '.')) :=
    Text.splitOn_head name '.'
  rw [eq]
  obtain ⟨_,start⟩ := List.head?_eq_some_iff.mp h
  rw [start]
  rfl

theorem private_path {name : String} (h : name.toList.head? = some '(') : FieldProjection.path? name = none := by
  unfold FieldProjection.path?
  cases eq : name.splitOn "." with
  | nil => simp
  | cons root rest =>
    have valid := prefix_ h
    rw [eq] at valid
    have bad := invalid (name:=root) valid
    have generated : ¬ Vive.Identifier.privateName root := by
      simp [Vive.Identifier.privateName,initial (name := root) valid,
        show Vive.Identifier.privatePrefix.front = '#' from rfl]
    have plain : ¬(Vive.SourceSlots.operandLabel? root).isSome := by
      intro hit
      have first := ((Grammar.Lexical.quotedOperand_iff root).mp hit).front
      rw [initial (name := root) valid] at first
      contradiction
    cases rest <;> simp [Vive.SourceSlots.operandRoot,bad,plain,generated,guard]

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
