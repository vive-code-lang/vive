-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Links

/-! A declared origin of a returned reference or slice identifies a
    live input descriptor by name and ordinal in the parameter list. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
variable {g : Env} {s : Slot} {d : Proc} {i j : Nat}

def index (d : Proc) (name : String) := (d.args.map (·.name)).idxOf name

def Lender (d : Proc) (dst : Slot) (i : Nat) :=
  ∃ src : Slot, d.args[i]? = some src ∧ src.live ∧ readType src.ty ∧ src.name ∈ dst.roots ∧ index d src.name = i

theorem Lender.original (h : Lender d dst i) : Original d i :=
  let ⟨src,hit,live,kind,_⟩ := h
  ⟨src,hit,live,read_loan kind⟩

theorem argument_slot (hit : d.args[i]? = some s) : (g.withProc d).slot i = s := by
  simp [Env.slot,Env.withProc,Proc.slots,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]

theorem Lender.kind (h : Lender d dst i) : readType ((g.withProc d).ty i) := by
  obtain ⟨src,found,_,kind,_⟩ := h
  simpa [Env.ty,argument_slot found] using kind

theorem lender_type {dst src : Ty} (read : readType dst) (match_ : lends dst src) : readType src := by
  cases dst <;> first | contradiction | exact match_

theorem read_output (sig : Signature (g.withProc d)) (kind : readType s.ty) (named : s.origins.isSome)
    (hit : s ∈ d.slots) : s ∈ d.args := by
  obtain arg | local_ := List.mem_append.mp hit
  · exact arg
  obtain ⟨i,inside,slot⟩ := List.mem_iff_getElem.mp hit
  have found : (g.withProc d).slots[i]? = some s := by simp [Env.withProc,inside,slot]
  have roots := (sig.declared (Array.getElem?_eq_some_iff.mp found).1).2
  simp only [Env.slot,found,Option.getD_some,RootsMatch,read_scope kind] at roots
  obtain ⟨output,_⟩ := (roots named).2.2.2.resolve_right (by
    intro shared
    simp only [Slot.localWindow,Bool.and_eq_true,beq_iff_eq] at shared
    rw [shared.1.1.1] at kind
    contradiction)
  have name := sig.2.2.2.2.2.2.1 _ (List.mem_append.mpr output)
  have unique : ((d.args.map (·.name)) ++ (d.locals.map (·.name))).Nodup := by simpa [Env.withProc,Proc.slots] using sig.2.1
  exact ((List.pairwise_append.mp unique).2.2 _ name _ (List.mem_map_of_mem local_) rfl).elim

theorem named_lender (sig : Signature (g.withProc d)) (kind : readType s.ty) (named : s.origins.isSome)
    (member : s ∈ d.args) (root : n ∈ s.roots) : Lender d s (index d n) := by
  obtain ⟨_,valid,_,roots⟩ := sig.formal member
  obtain ⟨src,inside,rfl,live,_⟩ := roots n root
  have names : ((d.args.map (·.name)) ++ (d.locals.map (·.name))).Nodup := by simpa [Env.withProc,Proc.slots] using sig.2.1
  have unique := (List.pairwise_append.mp names).1
  have hit := named_index unique inside
  simp only [RootsMatch,read_scope kind] at valid
  have formal : ¬s.localWindow d.args d.locals := by
    have present : d.args.any (·.name == s.name) := List.any_eq_true.mpr ⟨s,member,by simp⟩
    simp [Slot.localWindow,present]
  obtain ⟨slot,found,loans⟩ := ((valid named).2.2.2.resolve_right formal).2 _ root
  have eq : src = slot := by
    have name := List.find?_some found
    have match_ := named_index unique (List.mem_of_find?_eq_some found)
    rw [eq_of_beq name,hit] at match_
    exact Option.some.inj match_
  rcases loans with loans | region
  · exact ⟨src,hit,live,eq.symm ▸ lender_type kind loans,root,rfl⟩
  have window := Proc.regionLender_window region
  cases ty : s.ty <;> simp [ty, readType, Ty.isWindow, Ty.isTypedView, Ty.isByteView] at kind window

theorem lender (sig : Signature (g.withProc d)) (read : readType ((g.withProc d).ty i))
    (declared : (g.withProc d).roots i = some src) (parent : j ∈ src.roots) :
    Lender d ((g.withProc d).slot i) j := by
  let s := (g.withProc d).slot i
  have named : s.origins.isSome := by
    have ok : ((g.withProc d).roots i).isSome := by simp [declared]
    simpa [Env.roots,origins,s] using ok
  have inside := roots_bound declared
  have slot : s ∈ d.slots := by
    have hit : (g.withProc d).slots[i]? = some s := by simp [s,Env.slot,inside]
    exact List.mem_of_getElem? (by simpa [Env.withProc] using hit)
  have formal := read_output sig read named slot
  rw [roots_indices declared] at parent
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp parent
  obtain ⟨root,member,eq,_⟩ := (sig.formal formal).2.2.2 n mem
  have name : n ∈ d.args.map (·.name) := List.mem_map.mpr ⟨root,member,eq⟩
  have res := named_lender sig read named formal mem
  change Lender d s ((d.slots.map (·.name)).idxOf n)
  simpa [Proc.slots,List.idxOf_append,name,index] using res

end Vive.Core.Reference.Typed.Loans
