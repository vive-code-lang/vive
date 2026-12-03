-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Destruction
import ViveProofs.Typing.Producer.ReadTable

/-! A write through a projected home requires disjoint operands and
    no active loan rooted at an overlapping place. The reaching
    definitions of potential holders suffice to prove that exclusion. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

def placeAt (locations : Array (Nat × List Nat)) (g : Env) (t : Residence.Table) (pc : Nat) : Instr → Prop
  | .step op .. => partitioned g op ∨ PlaceAccess locations op fun i =>
      ∀ j ∈ List.range g.slots.size, placeOverlap locations i j → t.available pc j
  | _ => True

instance : Decidable (placeAt a g t pc ins) := by unfold placeAt; split <;> infer_instance

def PlaceSites (g : Env) (t : Residence.Table) (code : Array Instr) :=
  let locations := Slot.addresses g.slots
  ∀ site ∈ code.toList.zipIdx, placeAt locations g t site.2 site.1

instance : Decidable (PlaceSites g t code) := by unfold PlaceSites; infer_instance

def Placement (g : Env) (t : Residence.Table) (code : Array Instr) :=
  NoPlaces g ∨ DescriptorHomes g ∧ PlaceSites g t code

instance : Decidable (Placement g t code) := by unfold Placement; infer_instance

theorem Placement.descriptors (h : Placement g t code) : DescriptorHomes g :=
  h.elim (fun flat _ _ _ _ j _ => flat.unplaced j) And.left

theorem Placement.separate (ok : FormedBody p q plan) (made : Issued q c tab) (links : Links p q c)
    (placed : Placement (env p q.decl plan) (Residence.predicates (env p q.decl plan) q.code) q.code)
    (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : tab pc = some row) (fetch : q.code[pc]? = some (.step op y n)) :
    SeparatePlaces (env p q.decl plan) row.live op := by
  let g := env p q.decl plan
  rcases placed with flat | ⟨_,sites⟩
  · exact .inr (.inl (by rw [show g.slots.any _ = false from flat]; rfl))
  have picked := sites (.step op y n,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using fetch))
  rcases picked with part | accesses
  · exact .inl part
  right; right
  have legal := ((ok.closed made links facts).1 pc row active).legal
  dsimp only [PlaceAccess]
  intro a ha mode
  obtain ⟨args,loans⟩ := accesses a ha mode
  refine ⟨args,fun v held j member => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro overlap
  obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp (show v ∈ row.live by simpa using held)
  have bound := (legal.2 i (legal.1 ▸ hi)).bound
  rw [getElem!_pos row.live i hi,eq] at bound
  have allowed := loans j (List.mem_range.mpr (bound j member)) overlap
  have free := Residence.available ok made links facts active allowed
  obtain ⟨_,bad,_⟩ := (free.available (w:=none)) v held member
  contradiction

end ViveProofs.Typing.Producer
