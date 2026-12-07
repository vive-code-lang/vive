-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Tokens
import Vive.Core.Check.Declared.BindingNames
import Vive.Core.Check.Visible
import ViveProofs.Diagnostics.Sites.Path

/-! A lexical comparison carries the name of a declared word in the body-visible scope. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

def bindSlot (s : Slot) := (s.name,s.ty)

def bindings (slots : List Slot) := slots.map bindSlot

def WordSlot (slots : List Slot) (n : String) := (n,Ty.word) ∈ bindings slots

def Visible (d : Proc) := WordSlot (ValueInputs.bodyScope d).slots

instance : Decidable (WordSlot slots s) := by unfold WordSlot; infer_instance

theorem WordSlot.member (hit : WordSlot slots n) : ∃ s ∈ slots, s.name = n ∧ s.ty = .word := by
  obtain ⟨s,where_,eq⟩ := List.mem_map.mp hit
  exact ⟨s,where_,Prod.mk.inj eq⟩

theorem WordSlot.mk (mem : s ∈ slots) (nm : s.name = n) (ty : s.ty = .word) : WordSlot slots n :=
  List.mem_map.mpr ⟨s,mem,by simp [bindSlot,nm,ty]⟩

theorem WordSlot.named (hit : WordSlot slots n) : slots.any (·.name == n) := by
  obtain ⟨s,mem,eq,_⟩ := hit.member
  exact List.any_eq_true.mpr ⟨s,mem,by simp [eq]⟩

theorem from_index (bound : (OperandScope.ofProc d).index name = .ok i)
    (ty : ((OperandScope.ofProc d).slot i).ty = .word) : WordSlot d.slots name := by
  obtain ⟨s,pos,eq⟩ := OperandScope.located _ bound
  refine .mk (List.mem_of_getElem? pos) eq ?_
  simpa [OperandScope.slot,OperandScope.ofProc,getElem!_def,pos] using ty

theorem WordSlot.at_ (hit : WordSlot d.slots name) (distinct : (names d).Nodup) : WordAt (OperandScope.ofProc d) name := by
  intro i found
  obtain ⟨s,mem,eq,ty⟩ := hit.member
  obtain ⟨k,index,other⟩ := OperandScope.located _ found
  have one := findDecl?_named (name:=fun (s : Slot) => s.name) distinct mem
  have two := findDecl?_named (name:=fun (s : Slot) => s.name) distinct (List.mem_of_getElem? index)
  dsimp only [] at one two
  rw [eq] at one
  rw [other] at two
  cases Option.some.inj (one.symm.trans two)
  simpa [OperandScope.slot,OperandScope.ofProc,getElem!_def,index] using ty

private theorem unpool (s : Slot) : bindSlot (Admission.unpool s) = bindSlot s := by
  unfold Admission.unpool
  split <;> rfl

private theorem framed (d : Proc) : bindings (Admission.frameDecl d).slots = bindings d.slots := by
  simp [bindings,Proc.slots,Admission.frameDecl,Admission.beforePromising,List.map_map,Function.comp_def,unpool]

attribute [local irreducible] Admission.CallScope.apply

theorem visible {o : Admission.Origin} {s : Diagnostics.Sites.Path o} (frame : o.Frame q s.candidate) (impl : Typing.body q) :
    bindings s.resolver.input.slots = bindings (ValueInputs.bodyScope q.decl).slots := by
  have equal := congrArg (fun d => bindings d.slots) (frame.visible s.read impl).symm
  simp only [framed] at equal
  exact equal

end ViveProofs.Execution.Specialization
