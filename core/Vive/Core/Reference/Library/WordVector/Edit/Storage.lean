-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Buffer

/-! Connect the buffer effects to the modeled Reference primitives.
    Invalid indices retain the entire original frame and memory. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Buffer
variable {v : Buffer} {f : Slots}

theorem back_read (exists_ : v.len ≠ 0) : v.items.back? = some v.back := by
  have lt : v.last < v.items.size := last_lt exists_
  rw [Array.back?_eq_getElem?]
  change v.items[v.last]? = _
  rw [back,get,getElem?_pos v.items _ lt,getElem!_pos v.items _ lt]

theorem back_missing (empty : v.len = 0) : v.items.back? = none := by
  apply Array.back?_eq_none_iff.mpr
  exact Array.size_eq_zero_iff.mp empty

@[simp] theorem pop_data (v : Buffer) : v.pop.data = v.data.pop := Array.map_pop

theorem take (source : Holds f src v) :
    runOp policy f m (.take src dst) =
      .ok (if v.len = 0 then ⟨false,f,m⟩
        else ⟨true,(f.set! src (some v.pop.owner)).set! dst (some (.word v.back)),m⟩) := by
  have h := source.capacity
  have mapped : v.data.back? = v.items.back?.map Value.word := Array.back?_map
  by_cases empty : v.len = 0
  · simp only [runOp,h,mapped,back_missing empty,empty,↓reduceIte,bind,Except.bind,pure,Except.pure]; rfl
  · simp only [runOp,h,mapped,back_read empty,owner,pop_data,pop_cap,empty,↓reduceIte,
      bind,Except.bind,pure,Except.pure]; rfl

theorem drop_op (h : liveAt f i = .ok v.owner) :
    runOp policy f m (.drop i) = .ok ⟨true,f.set! i none,v.disposed m⟩ := by
  simp only [runOp,h,release,bind,Except.bind,pure,Except.pure]

private theorem swap_data (v : Buffer) (i j : Nat) :
    IndexedBuffer.swap v.data i j = if i < v.len ∧ j < v.len then some (v.swap i j).data else none := by
  by_cases hi : i < v.items.size <;> by_cases hj : j < v.items.size <;>
    simp [data,swap,IndexedBuffer.swap,len,hi,hj,Array.swap]

theorem swap_op (source : Holds f src v) (a : readArg f left = .ok i) (b : readArg f right = .ok j) :
    runOp policy f m (.swap src left right) =
      .ok (if i.toNat < v.len ∧ j.toNat < v.len then ⟨true,f.set! src (some (v.swap i.toNat j.toNat).owner),m⟩
        else ⟨false,f,m⟩) := by
  simp only [runOp,source.capacity,a,b,swap_data,bind,Except.bind,pure,Except.pure]
  by_cases ok : i.toNat < v.len ∧ j.toNat < v.len <;> simp [ok,owner]

private theorem exchanged (v : Buffer) (i : Nat) (x : UInt64) :
    IndexedBuffer.exchange v.data i (.word x) =
      if i < v.len then some ((v.replace i x).data,.word (v.get i)) else none := by
  by_cases hi : i < v.items.size
  · simp [IndexedBuffer.exchange,get,len,data,replace,hi,getElem!_pos v.items i hi,Array.set!_eq_setIfInBounds,Array.setIfInBounds]
  · simp [IndexedBuffer.exchange,len,data,hi]

theorem exchange (source : liveAt f src = .ok v.owner) (pos : readArg f index = .ok i)
    (item : liveAt f slot = .ok (.word value)) :
    runOp policy f m (.exchange src index slot) =
      .ok (if i.toNat < v.len then
        ⟨true,(f.set! src (some (v.replace i.toNat value).owner)).set! slot (some (.word (v.get i.toNat))),m⟩
        else ⟨false,f,m⟩) := by
  have array := (show Holds f src v from .inl source).capacity
  simp only [runOp,source,owner,array,pos,item,exchanged,replace_cap,bind,Except.bind,pure,Except.pure]
  by_cases ok : i.toNat < v.len <;> simp [ok]

end Buffer

end Vive.Core.Reference.Library.WordVector
