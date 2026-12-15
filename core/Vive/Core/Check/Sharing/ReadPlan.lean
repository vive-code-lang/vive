-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs
import Vive.Core.Typing.Contracts

/-! Read-only inference follows forwarding edges to a closed list of
    formal positions, including recursive call components. -/
namespace Vive.Core.ScalarInputs
open Typing

theorem direct_keeps (ok : untouched i op) : formalKeeps d i op := by
  unfold formalKeeps
  split <;> try contradiction
  obtain ⟨slots,eq,miss⟩ := Range.preservesSlot_on_edge ok true
  have known : written true op = some slots := by
    unfold written
    split <;> first | exact eq | contradiction
  simp [primitiveKeeps,known,miss]

private theorem direct_permits (ok : keeps i ins) : permits d xs i ins := by
  unfold permits permitsWith
  split
  · rename_i name ts args windows y n
    have no : i ∉ args := by simpa [keeps,untouched,Range.preservesSlot,Range.writtenSlots] using ok
    apply List.all_eq_true.mpr
    rintro ⟨a,j⟩ h
    have at_ := List.mem_zipIdx_iff_getElem?.mp h
    have hi : a ≠ i := fun e => no (e ▸ List.mem_of_getElem? at_)
    simp [hi]
  · exact direct_keeps ok
  · rfl

inductive Confirmed (xs : List Formal) (q : CheckedProc) (i : Nat) : Prop where
  | linked (leaf : q.decl.nativeLeaf = some (.linked w)) (position : i ∈ w.readOnly)
  | external (data : Foreign.retainedInput q.decl i)
  | checked (input : eligible q i) (code : q.code.all (permits q.decl xs i))

def ReadPlan (p : Checked) (key : Formal) :=
  ∃ plan : List Formal, key ∈ plan ∧ ∀ k ∈ plan, Found (p.findProc? k.1) fun q => Confirmed plan q k.2

private theorem one (found : p.findProc? q.decl.name = some q) (h : Confirmed [(q.decl.name,i)] q i) :
    ReadPlan p (q.decl.name,i) := by
  refine ⟨[(q.decl.name,i)],by simp,?_⟩
  simpa using (show Found (p.findProc? q.decl.name) _ from ⟨q,found,h⟩)

private theorem verified (eq : ctx.find? = p.findProc?) (h : validates p xs key ctx) :
    Found (p.findProc? key.1) fun q => Confirmed xs q key.2 := by
  cases get : p.findProc? key.1 <;> simp only [validates,validatesWith,eq,get,Option.any,Bool.and_eq_true] at h <;> try contradiction
  exact ⟨_,rfl,.checked h.1 h.2⟩

private theorem direct (found : p.findProc? q.decl.name = some q) (checked : readOnly q i) :
    ReadPlan p (q.decl.name,i) := by
  simp only [readOnly,Bool.and_eq_true,Array.all_eq_true] at checked
  refine one found (.checked checked.1 ?_)
  exact Array.all_eq_true.mpr fun _ mem => direct_permits (checked.2 _ mem)

private theorem preserves_plan (eq : ctx.find? = p.findProc?) (found : p.findProc? q.decl.name = some q)
    (h : preserves p q i ctx) : ReadPlan p (q.decl.name,i) := by
  simp only [preserves,Frontier.withPlan,Id.run,pure,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  rcases h with h | ⟨key,all⟩
  · exact direct found h.2
  exact ⟨_,key,fun k mem => verified eq (all k mem)⟩

theorem accepts_plan (found : p.findProc? q.decl.name = some q) (eq : ctx.find? = p.findProc?)
    (h : acceptsReadOnly p q i ctx) : ReadPlan p (q.decl.name,i) := by
  unfold acceptsReadOnly at h
  simp only [Id.run,pure] at h
  split at h
  · rename_i w leaf
    exact one found (.linked leaf (List.contains_iff_mem.mp h))
  split at h
  · exact one found (.external h)
  split at h
  · rename_i ok
    exact preserves_plan eq found ok
  split at h <;> try contradiction
  change (_ && _) = true at h
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  refine ⟨_,h.1,fun k mem => ?_⟩
  have ok := h.2 k mem
  split at ok
  · rename_i w leaf
    obtain ⟨q,lookup,hit⟩ := Option.bind_eq_some.mp leaf
    exact ⟨q,eq ▸ lookup,.linked hit (List.contains_iff_mem.mp ok)⟩
  exact verified eq ok

end Vive.Core.ScalarInputs

