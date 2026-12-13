-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Access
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

theorem lender_type {dst src : Ty} (read : readType dst) (match_ : dst.acceptsLoanOrigin src) : readType src := by
  cases dst <;> first | contradiction | exact match_

/-- A declared reference or slice either returns to the caller or
    borrows directly from its incoming read-only descriptors. -/
theorem read_sources (sig : Signature (g.withProc d)) (kind : readType s.ty) (named : s.origins.isSome)
    (hit : s ∈ d.slots) : s ∈ d.args ∨ ∃ elem, s.ty = .slice elem ∧
      ∀ n ∈ s.roots, ∃ src ∈ d.args, src.name = n ∧ src.live ∧ readType src.ty := by
  obtain arg | local_ := List.mem_append.mp hit
  · exact .inl arg
  obtain ⟨i,inside,slot⟩ := List.mem_iff_getElem.mp hit
  have found : (g.withProc d).slots[i]? = some s := by simp [Env.withProc,inside,slot]
  have roots := (sig.declared (Array.getElem?_eq_some_iff.mp found).1).2
  simp only [Env.slot,found,Option.getD_some,RootsMatch,read_scope kind] at roots
  rcases (roots named).2.2.2 with ⟨output,_⟩ | shared
  · have name := sig.2.2.2.2.2.2.1 _ (List.mem_append.mpr output)
    have unique : ((d.args.map (·.name)) ++ (d.locals.map (·.name))).Nodup := by simpa [Env.withProc,Proc.slots] using sig.2.1
    exact ((List.pairwise_append.mp unique).2.2 _ name _ (List.mem_map_of_mem local_) rfl).elim
  right
  change s.localWindow d.args d.locals at shared
  simp only [Slot.localWindow, Bool.and_eq_true] at shared
  obtain ⟨⟨⟨permitted,_⟩,_⟩,inputs⟩ := shared
  obtain ⟨t,ty⟩ : ∃ elem, s.ty = .slice elem := by
    cases t : s.ty <;> first | exact ⟨_,rfl⟩ | simp [t,readType,Ty.isWindow,Ty.isByteView,Ty.isTypedView] at kind permitted
  refine ⟨t,ty,fun n member => ?_⟩
  have input := List.all_eq_true.mp inputs n member
  rcases Bool.or_eq_true_iff.mp input with input | localRef
  · cases h : d.args.find? (·.name == n) with
    | none => simp [h] at input
    | some src =>
      simp only [h,Option.any_some,Bool.and_eq_true] at input
      have key := List.find?_some h
      refine ⟨src,List.mem_of_find?_eq_some h,eq_of_beq key,input.1,?_⟩
      rw [ty] at input
      exact input.2
  · simp [ty,Ty.isWindow,Ty.isByteView,Ty.isTypedView] at localRef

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
  rw [roots_indices declared] at parent
  obtain ⟨n,mem,rfl⟩ := List.mem_map.mp parent
  have evidence : n ∈ d.args.map (·.name) ∧ Lender d s (index d n) := by
    rcases read_sources sig read named slot with formal | ⟨_,_,inputs⟩
    · obtain ⟨root,member,eq,_⟩ := (sig.formal formal).2.2.2 n mem
      exact ⟨List.mem_map.mpr ⟨root,member,eq⟩,named_lender sig read named formal mem⟩
    obtain ⟨root,member,rfl,active,shared⟩ := inputs n mem
    have names : ((d.args.map (·.name)) ++ (d.locals.map (·.name))).Nodup := by simpa [Env.withProc,Proc.slots] using sig.2.1
    exact ⟨List.mem_map_of_mem member,root,named_index (List.pairwise_append.mp names).1 member,active,shared,mem,rfl⟩
  obtain ⟨name,res⟩ := evidence
  change Lender d s ((d.slots.map (·.name)).idxOf n)
  simpa [Proc.slots,List.idxOf_append,name,index] using res

end Vive.Core.Reference.Typed.Loans
