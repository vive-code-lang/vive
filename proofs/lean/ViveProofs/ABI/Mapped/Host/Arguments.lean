-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Host.Inputs
import ViveProofs.ABI.Mapped.Bodies.Frames
import ViveProofs.HostEntry.Arguments

/-! Bind in public declaration order, retaining the vacancy of every
fresh result. The corresponding private worker cells are initialized
from the public input values or descriptors. -/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Native.MappedC Reference
open Vive.C.Mapped.Body (Space Cells)
open ViveProofs.HostEntry (Initial Arguments)
open Native.MappedC.Bodies (inputs select)
open Bodies (Rep Holds)

inductive Inputs (s : Schema) (m : Space) (c : Cells) : Nat → List Slot → List HostInput → Prop where
  | nil : Inputs s m c i [] []
  | vacant (empty : slot.live = false) (tail : Inputs s m c (i+1) ss xs) :
      Inputs s m c i (slot::ss) xs
  | live (have_ : slot.live) (data : Supplied s m slot.ty (c i) x) (tail : Inputs s m c (i+1) ss xs) :
      Inputs s m c i (slot::ss) (x::xs)

variable {schema : Schema} {space : Space} {cells : Cells}

private def Matches (schema : Schema) (space : Space) (cells : Cells) (i : Nat) (ss : List Slot) (slots : List (Option Value))
    (m : Memory) :=
  ∀ j slot t, ss[j]? = some slot → slot.live → logical slot.ty = some t → Rep schema space m t (cells (i+j)) slots[j]?.join

private theorem supplies (match_ : Inputs schema space cells i ss xs) (start : Nat) :
    ∃ slots added, Arguments schema.records ss xs start slots added ∧ slots.length = ss.length ∧
      ∀ mem, Located mem start added → Matches schema space cells i ss slots mem := by
  induction match_ generalizing start with
  | nil => exact ⟨[],#[],.nil,rfl,by simp [Matches]⟩
  | vacant empty _ ih =>
    obtain ⟨vs,more,args,sz,matched⟩ := ih start
    refine ⟨none :: vs,more,.vacant empty args,by simp [sz],?_⟩
    intro mem stored j slot t pos live kind
    cases j with
    | zero => cases pos; simp [empty] at live
    | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using matched mem stored j _ _ pos live kind
  | live ok item _ ih =>
    obtain ⟨x,data,val,model⟩ := item.provides start
    obtain ⟨vs,more,args,sz,matched⟩ := ih (start+data.size)
    refine ⟨some x::vs,data++more,.live ok val args,by simp [sz],?_⟩
    intro mem stored j slot t pos live kind
    cases j with
    | zero =>
      cases pos
      exact model mem (Located.left stored) t kind
    | succ j =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using matched mem (Located.right stored) j _ _ pos live kind

private theorem input {proc : CheckedProc} (has : (i,t) ∈ inputs proc) :
    ∃ slot, proc.decl.args[i]? = some slot ∧ slot.live ∧ logical slot.ty = some t := by
  obtain ⟨⟨slot,j⟩,rank,eq⟩ := List.mem_filterMap.mp has
  change (if slot.live then (logical slot.ty).map (j,·) else none) = some (i,t) at eq
  split at eq <;> try contradiction
  rename_i ok
  obtain ⟨_,ty,same⟩ := Option.map_eq_some'.mp eq
  cases same
  exact ⟨slot,List.mem_zipIdx_iff_getElem?.mp rank,ok,ty⟩

theorem transport {p q : CheckedProc} (size : args.size = p.decl.args.length)
    (eq : inputs p = inputs q) (h : Holds schema space m (inputs p) cells (entrySlots p args)) :
    Holds schema space m (inputs q) cells (entrySlots q args) := by
  intro i t hit
  rw [← eq] at hit
  obtain ⟨_,pos,_⟩ := input hit
  have room : i < args.size := by rw [size]; exact (List.getElem?_eq_some_iff.mp pos).1
  have rep := h hit
  simpa only [entrySlots,Array.getElem?_append_left room] using rep

theorem Inputs.bound {g : Checked} {proc : CheckedProc} (h : Inputs ⟨g.records,b⟩ space cells 0 proc.decl.args xs) :
    ∃ args mem, Initial g proc.decl xs args mem ∧ args.size = proc.decl.args.length ∧
      Holds ⟨g.records,b⟩ space mem (inputs proc) cells (entrySlots proc args) := by
  obtain ⟨vs,added,args,sz,models⟩ := supplies h g.byteData.size
  let m : Memory := {regions := g.byteData.map ByteArray.mk ++ added}
  refine ⟨vs.toArray,m,⟨added,args,rfl⟩,by simpa,?_⟩
  have loc : Located m g.byteData.size added := by
    have part : Located m (g.byteData.map ByteArray.mk).size added := Located.appended (g.byteData.map ByteArray.mk) added
    rw [Array.size_map] at part
    exact @part
  intro i t mem_
  obtain ⟨slot,pos,live,typed⟩ := input mem_
  have room : i < vs.toArray.size := by simpa [sz] using (List.getElem?_eq_some_iff.mp pos).1
  rw [entrySlots,Array.getElem?_append_left room]
  simpa using models m loc i slot t pos live typed

end ViveProofs.ABI.Mapped.Host
