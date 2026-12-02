-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.RepeatedStoreBounds

namespace Vive.Core.Reference.Interleaving

/-- Byte coordinates use the region and absolute offset of the actual Memory. -/
abbrev Addresses := Nat → Nat → Prop

def covers (v : ByteView) (r i : Nat) : Prop :=
  v.region = r ∧ v.start ≤ i ∧ i < v.start + v.length

def valid (m : Memory) (v : ByteView) : Prop :=
  v.region < m.regions.size ∧ v.start + v.length ≤ m.regions[v.region]!.size ∧
  !m.vacantRegions.contains v.region

/-- A step can change existing bytes, without moving their backing or
    changing allocator, disposal or external-handle state. -/
structure Confined (writes : Addresses) (m n : Memory) : Prop where
  frame : n = {m with regions := n.regions}
  count : n.regions.size = m.regions.size
  extent : ∀ r : Nat, n.regions[r]!.size = m.regions[r]!.size
  outside : ∀ r i, ¬writes r i → n.regions[r]!.data[i]? = m.regions[r]!.data[i]?

theorem Confined.refl : Confined writes m m := ⟨rfl,rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem Confined.weaken (h : Confined l m n) (sub : ∀ r i, l r i → w r i) : Confined w m n :=
  ⟨h.frame,h.count,h.extent,fun r i other => h.outside r i (fun hit => other (sub r i hit))⟩

theorem Confined.trans (a : Confined w m n) (b : Confined w n p) : Confined w m p :=
  ⟨by rw [b.frame,a.frame], b.count.trans a.count, fun r => (b.extent r).trans (a.extent r),
    fun r i h => (b.outside r i h).trans (a.outside r i h)⟩

theorem Confined.valid (h : Confined w m n) (fit : valid m v) : valid n v := by
  unfold Interleaving.valid at *
  rw [h.count, h.extent, h.frame]
  exact fit

private theorem extent (data : ByteArray) (n : Nat) :
    (CopyBytes.writeBytes data start lane n).size = data.size := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [CopyBytes.writeBytes,ByteArray.size,ByteArray.set!,Array.set!_eq_setIfInBounds] using ih

private theorem other (data : ByteArray) (n : Nat) (apart : i < start ∨ start+n ≤ i) :
    (CopyBytes.writeBytes data start lane n).data[i]? = data.data[i]? := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have neq : start+k ≠ i := by omega
    simpa [CopyBytes.writeBytes,ByteArray.set!,Array.set!_eq_setIfInBounds,neq] using ih (by omega)

theorem replaceRegion {data : ByteArray} (v : ByteView)
    (size : data.size = m.regions[v.region]!.size)
    (kept : ∀ i, ¬covers v v.region i → data.data[i]? = m.regions[v.region]!.data[i]?) :
    Confined (covers v) m {m with regions := m.regions.set! v.region data} := by
  by_cases fit : v.region < m.regions.size
  rotate_left
  · simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,fit] using
      (Confined.refl (writes := covers v) (m := m))
  let next := m.regions.set! v.region data
  have same : next[v.region]! = data := by
    simp [next,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Array.set!_eq_setIfInBounds,fit]
  have rest (r : Nat) (diff : v.region ≠ r) : next[r]! = m.regions[r]! := by
    simp [next,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Array.set!_eq_setIfInBounds,diff]
  change Confined (covers v) m {m with regions := next}
  refine ⟨rfl,by simp [next,Array.set!_eq_setIfInBounds],?_,?_⟩
  · intro r
    change next[r]!.size = _
    by_cases eq : v.region = r
    · subst r; rw [same,size]
    · rw [rest r eq]
  · intro r i apart
    change next[r]!.data[i]? = _
    by_cases eq : v.region = r
    · subst r; rw [same]; exact kept i apart
    · rw [rest r eq]

private theorem fits {layout : ByteLayout} (v : ByteView) (room : j + layout.bytes ≤ v.length) :
    Confined (covers v) m (RepeatedStores.writeField v m j word layout) := by
  apply replaceRegion v (extent _ _)
  intro i apart
  apply other
  unfold covers at apart
  omega

theorem field {layout : ByteLayout} (v : ByteView) (_fit : valid m v) (room : j + layout.bytes ≤ v.length) :
    Confined (covers v) m (RepeatedStores.writeField v m j word layout) := fits _ room

theorem observed_store (raw : runOp policy s m (.byteStore dst cursor value layout) = .ok out) :
    ∃ v, readByteView s dst = .ok v ∧ Confined (covers v) m out.mem := by
  obtain ⟨v,view,next⟩ := Result.bind_ok raw
  obtain ⟨addr,index,next⟩ := Result.bind_ok next
  obtain ⟨word,read,done⟩ := Result.bind_ok next
  refine ⟨v,view,?_⟩
  dsimp only at done
  split at done
  · cases done; exact .refl
  rename_i valid
  have bounds : addr.toNat + layout.bytes ≤ v.length ∧ word ≤ layout.maxValue := by simpa using valid
  rw [RepeatedStores.run_store_field view index read bounds.1 bounds.2] at raw
  cases raw
  exact fits _ bounds.1

/-- The interpreter either commits a complete, in-bounds field or refuses
    with the entire input memory intact. -/
theorem store (view : readByteView s dst = .ok v) (fit : valid m v)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word) :
    ∃ ok n, runOp policy s m (.byteStore dst cursor value layout) = .ok ⟨ok,s,n⟩ ∧
      Confined (covers v) m n := by
  by_cases range : addr.toNat + layout.bytes ≤ v.length ∧ word ≤ layout.maxValue
  · exact ⟨true,_,RepeatedStores.run_store_field view index read range.1 range.2,field _ fit range.1⟩
  · have bad : (decide (addr.toNat + layout.bytes > v.length) || decide (word > layout.maxValue)) = true := by
      by_cases room : addr.toNat + layout.bytes ≤ v.length
      · have exceeds := UInt64.not_le.mp (fun small => range ⟨room,small⟩)
        simp [exceeds]
      · simp [Nat.lt_of_not_ge room]
    exact ⟨false,m,by simp only [runOp,view,index,read,bind,Except.bind,pure,Except.pure,bad,ite_true],.refl⟩

end Vive.Core.Reference.Interleaving
