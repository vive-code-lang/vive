-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Equality
import ViveProofs.Libraries.Slices.Keys

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace WordEquality

def code : List Instr :=
  [.step (.equalViews 3 0 1) 1 1,
   .step (.scalar 2 (.integer ⟨.eq,IntDomain.word.rep,.word⟩ (.reg 3) (.lit 1))) 2 2,
   .ret true]

def args (a b : View) (out : Option Value) := #[a.slot,b.slot,out]

def region (a : View) := a.data.extract a.first (a.first+a.n)

def Words (v : View) := ∀ x ∈ v.data, ∃ w, x = Value.word w

/-- Only integer constructors compare equal, and each equals itself. -/
theorem equal_region {xs ys : Array Value}
    (ints : ∀ x ∈ xs, (∃ n, x = .word n) ∨ (∃ n, x = .octet n)) :
    xs.isEqv ys equalInteger = true ↔ xs = ys := by
  rw [Array.isEqv_iff_rel]
  constructor
  · rintro ⟨size,eq⟩
    apply Array.ext size
    intro i hi _
    have same := eq i hi
    unfold equalInteger at same
    split at same <;> simp_all
  · rintro rfl
    refine ⟨rfl,fun i hi => ?_⟩
    rcases ints _ (Array.getElem_mem (xs := xs) hi) with ⟨_,eq⟩ | ⟨_,eq⟩ <;> simp [eq,equalInteger]

set_option maxRecDepth 2048 in
theorem run (body : Body q code 1) (a : Words v) (_b : Words pat) :
    Decides p pol q m (args v pat) (region v = region pat) := by
  let s := (Bank.empty.set 0 v.slot).set 1 pat.slot
  have left : liveAt (packed 4 s) 0 = .ok v.value := rfl
  have right : liveAt (packed 4 s) 1 = .ok pat.value := rfl
  let t := (region v).isEqv (region pat) equalInteger
  have compare : equalViewValues (packed 4 s) m 0 1 = .ok t := by
    simp [equalViewValues,readSlice,left,right,View.value,View.range,bind,pure,Except.bind,Except.pure,
      t,region,IndexedBuffer.equalSlices_eq,IndexedBuffer.materialize,Array.toSubarray,v.inside,pat.inside]
  have semantic : t = true ↔ region v = region pat := by
    apply equal_region
    intro x h
    obtain ⟨i,hi,rfl⟩ := Array.mem_extract_iff_getElem.mp h
    exact .inl (a _ (Array.getElem_mem _))
  apply decideResult
  refine Produces.start body (s := s) (n := 4) ?_ rfl
  refine At.write (body.site 0) 3 (StructuralKeys.bit t) ?_ ?_
  · simp [runOp,compare,StructuralKeys.bit,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
  refine At.write (body.site 1) 2 (StructuralKeys.bit t) ?_ ?_
  · cases t <;> rfl
  exact At.finish (body.site 2) (args v pat (word (StructuralKeys.bit t))) rfl ⟨t,rfl,rfl,rfl,semantic⟩

end WordEquality

end ViveProofs.Libraries.Slices
