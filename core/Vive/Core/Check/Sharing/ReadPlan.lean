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

private theorem direct (found : p.findProc? q.decl.name = some q) (checked : readOnly q i) :
    ReadPlan p (q.decl.name,i) := by
  simp only [readOnly,Bool.and_eq_true,Array.all_eq_true] at checked
  refine one found (.checked checked.1 ?_)
  exact Array.all_eq_true.mpr fun _ mem => direct_permits (checked.2 _ mem)

theorem accepts_plan (found : p.findProc? q.decl.name = some q) (eq : ctx.find? = p.findProc?)
    (h : acceptsReadOnly p q i ctx) : ReadPlan p (q.decl.name,i) := by
  unfold acceptsReadOnly acceptsWith withGrant withGrants at h
  split at h
  · rename_i w leaf
    exact one found (.linked leaf (List.contains_iff_mem.mp h))
  split at h
  · exact one found (.external h)
  simp only [through,Frontier.withPlan,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  rcases h with h | ⟨root,all⟩
  · exact direct found h.2
  refine ⟨_,root,fun k mem => ?_⟩
  have ok := all k mem
  cases hit : p.findProc? k.1 <;> simp only [validatesWith,eq,hit,Option.any] at ok <;> try contradiction
  split at ok
  · rename_i w leaf
    exact ⟨_,rfl,.linked leaf (List.contains_iff_mem.mp ok)⟩
  · exact ⟨_,rfl,.checked (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2⟩

end Vive.Core.ScalarInputs
