-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Frame

/-! Every explicit duplication in a concrete typed instruction has a resource-free representation. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

def Duplicates (g : Env) (op : Op) := ∀ t, (.copy,t) ∈ usedBy g op → Inert g.records t

private theorem buffer {g : Env} (ty : SlotType g.records [] (g.ty i)) (eq : g.ty i = .buf t) :
    Representation g.records [] t := by
  rw [eq] at ty
  cases ty
  right
  exact ⟨_,by assumption⟩

theorem copy_form (sig : Signature g) (mono : g.caller.params = []) (types : HasOperands g op)
    (copy : (.copy,t) ∈ usedBy g op) : Representation g.records [] t := by
  have bounds := types.2.1
  have slot (i : Nat) (hi : i < g.slots.size) : SlotType g.records [] (g.ty i) := by
    have mem := slot_member g hi
    rw [← mono]
    exact (sig.2.2.2.2.2.2.2 _ mem).1
  cases op <;> try contradiction
  case relateRefs r _ _ _ => cases r <;> simp [usedBy] at copy
  case call => simp [usedBy] at copy
  case scalar i expr =>
    cases expr <;> simp [usedBy] at copy
    all_goals subst t; apply (slot i ?_).representation; operand_facts at bounds; first | assumption | exact bounds.1 | exact bounds.2
  case object o =>
    cases o <;> simp [usedBy] at copy
    subst t
    apply (slot _ ?_).representation
    operand_facts at bounds
    first | assumption | exact bounds.1 | exact bounds.2
  case copyWithin | copyFromSlice | extendWithin | appendSlice =>
    simp only [usedBy] at copy
    split at copy <;> try contradiction
    rename_i elem eq
    simp at copy
    subst t
    refine buffer (slot _ ?_) eq
    operand_facts at bounds
    first | assumption | exact bounds.1 | exact bounds.2
  all_goals simp [usedBy] at copy

theorem used_permission (typed : WellTyped p root n) (reach : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step op y z)) (used : duty ∈ usedBy (env p q.decl n.plan) op) : duty ∈ n.permissions := by
  obtain ⟨_,_,_,got,ok,_⟩ := site typed reach
  cases Option.some.inj (fetch.symm.trans got)
  apply ok.2.2
  cases h : Instr.faultArgsWith (fun name _ => n.faulty.contains name) (.step op y z) <;> simp only [needs,h]
  all_goals try apply List.mem_append_left
  all_goals cases op <;> first | exact used | contradiction

theorem duplicates (typed : WellTyped p root n) (reach : Reached p root n q pc)
    (fetch : q.code[pc]? = some (.step op y z)) (mono : q.decl.params = []) :
    Duplicates (env p q.decl n.plan) op := by
  have sig := (typed.atProc _ (reachable_typed typed reach).1).1.1
  have types := (local_operands typed reach fetch).1
  intro t used
  refine inert_declared typed.fields typed.permissions (.inl rfl) ?_ (copy_form sig mono types used)
  exact used_permission typed reach fetch used

end Vive.Core.Reference.Typed
