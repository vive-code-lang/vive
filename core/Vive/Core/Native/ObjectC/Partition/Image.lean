-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Pack

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

open C.Objects.Locals (patch)
variable {i j : Nat} {bytes : ByteArray}

private theorem singleton : (ObjectShape.scalar Ty.boolean).layout.size = 1 := by rw [ObjectShape.layout]
def word (b : Bool) : UInt64 := if b then 1 else 0
def flag (b : Bool) := Value.word (word b)

@[simp] theorem size_patch (a : ByteArray) (i : Nat) (b : Bool) : (patch a i b).size = a.size := by
  simp [patch,ByteArray.set!,ByteArray.size]

private theorem leaf (b : Bool) : Machine.Leaf .boolean (flag b) (word b) := by
  refine ⟨.word,?_⟩
  intro k st
  cases Option.some.inj st
  cases b <;> decide

private theorem bit (bound : i < bytes.size) :
    Update Machine.Leaf (.scalar .boolean) i (flag v) bytes (patch bytes i v) := by
  refine ⟨.scalar (leaf v) ?_,?_⟩
  · intro j hj
    rw [singleton] at hj
    have eq : j = 0 := by omega
    subst j
    change i < bytes.data.size at bound
    cases v <;> simp [fetch,patch,ByteArray.set!,bound,lane,word]
  · intro j ne
    have part : i ≠ j := by
      intro e
      subst j
      exact ne (.scalar (by omega) (by rw [singleton]; omega))
    exact Array.getElem?_setIfInBounds_ne part

theorem image (ok : aligned shape) (data : Packed bytes shape 0 (.record vals)) (fit : bytes.size = shape.layout.size)
    (child : (parts shape)[i]? = some (.scalar .boolean,off)) :
    off < bytes.size ∧ Update Machine.Leaf shape 0 (.record (vals.set i (flag v))) bytes (patch bytes off v) := by
  let path : Path shape [i] (.scalar .boolean) off := .step child .root
  have bound := (path.form ok).2
  rw [singleton] at bound
  have room : off < bytes.size := by omega
  obtain ⟨_,change,updated⟩ := path.edit ok data (fresh := flag v) (right := patch bytes off v) (by simpa using bit (v := v) room)
  obtain ⟨_,_,eq,pos,_⟩ := data.part child
  cases eq
  simp only [Reference.ObjectCodec.replace,pos,bind,Option.bind,pure,Option.pure_def] at change
  cases change
  exact ⟨room,updated⟩

private theorem unique {xs : List Nat} (distinct : xs.Nodup) (a : xs[i]? = some x) (b : xs[j]? = some y) (ne : i ≠ j) :
    x ≠ y := by
  have all := List.pairwise_iff_getElem.mp distinct
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp b
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact all i j u v h
  · exact (all j i v u h).symm

theorem Fields.updated (h : Fields s xs vs) (slot : xs[i]? = some dst) (different : xs.Nodup) :
    Fields (s.set! dst (some v)) xs (vs.set i v) := by
  refine ⟨by simpa using h.1,?_⟩
  intro j k at_
  obtain ⟨prev,value,loc⟩ := h.2 j k at_
  rw [List.getElem?_set]
  by_cases eq : i = j
  · subst j
    cases Option.some.inj (slot.symm.trans at_)
    have inside := (List.getElem?_eq_some_iff.mp value).1
    have fit := (Array.getElem?_eq_some_iff.mp loc).1
    simp [inside,fit]
  · have apart := unique different slot at_ eq
    exact ⟨prev,by simp [eq,value],by simp [apart,loc]⟩

end Vive.Core.Native.ObjectC.Partition
