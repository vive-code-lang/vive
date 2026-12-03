-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Worker

/-! Check the selected task’s record declaration and public
    argument liveness once for all jobs made of a fixed
    number of scalar words. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open FrameOccupancy.Composition (Shaped layout)
open Dialogue (Method)
variable {f : Method p dst}

def WordRecord (f : Method p dst) (n : Nat) : Prop :=
  let args := f.proc.decl.args
  args.map (·.live) = [true,false,false] ∧
    args[0]!.ty.isByteView = false ∧ layout p.records args[0]!.ty = .product (List.replicate n .word)

instance : Decidable (WordRecord f n) := by unfold WordRecord; infer_instance

private theorem scalarFields (xs : List UInt64) :
    ∀ t v, (t,v) ∈ (List.replicate xs.length Ty.word).zip (xs.map Value.word) → Shaped records (layout records t) v := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro t v h
    simp only [List.length_cons,List.replicate_succ,List.map_cons,List.zip_cons_cons,List.mem_cons] at h
    rcases h with eq|hit
    · cases eq; exact .word
    · exact ih _ _ hit

theorem WordRecord.suitable (xs : List UInt64) (h : WordRecord f xs.length) :
    Lane.suitable f (.record (xs.map Value.word)) := by
  obtain ⟨same,notView,correct⟩ := h
  have arity : f.proc.decl.args.length = 3 := by simpa using congrArg List.length same
  have lives (i : Nat) (slot : Slot) (found : f.proc.decl.args[i]? = some slot) :
      slot.live = decide (i = 0) := by
    have bound : i < 3 := arity ▸ (List.getElem?_eq_some_iff.mp found).1
    have eq := congrArg (fun xs : List Bool => xs[i]?) same
    simp only [List.getElem?_map,found,Option.map_some] at eq
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> exact Option.some.inj eq
  refine ⟨arity.symm,?_,?_,?_⟩
  · intro i slot found
    rw [lives i slot found]
    have bound : i < 3 := arity ▸ (List.getElem?_eq_some_iff.mp found).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl
  · intro i slot found live view
    have idx : i = 0 := of_decide_eq_true ((lives i slot found).symm.trans live)
    subst i
    have v : f.proc.decl.args[0]! = slot := by simp [List.getElem!_eq_getElem?_getD,found]
    rw [v,view] at notView
    cases notView
  · intro i slot found live
    have idx : i = 0 := of_decide_eq_true ((lives i slot found).symm.trans live)
    subst i
    have v : f.proc.decl.args[0]! = slot := by simp [List.getElem!_eq_getElem?_getD,found]
    rw [v] at correct
    rw [correct]
    exact ⟨.record (xs.map Value.word),rfl,.product (by simp) (scalarFields xs)⟩

end Vive.Core.Reference.Library.TaskGroup.Lane
