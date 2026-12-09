-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.RepeatedStoreBounds
import Vive.Core.Reference.ByteRegion

namespace Vive.Core.Reference.Interleaving

/-- Byte coordinates use the region and absolute offset of the actual Memory. -/
abbrev Addresses := ByteRegion → Nat → Prop

def covers (v : ByteView) (r : ByteRegion) (i : Nat) : Prop :=
  v.region = r ∧ v.start ≤ i ∧ i < v.start + v.length

def valid (m : Memory) (v : ByteView) : Prop :=
  v.region.valid m.regions ∧ v.start + v.length ≤ m.regions[v.region]!.size ∧
  v.region.stored?.all (fun i => !m.vacantRegions.contains i)

theorem valid.fresh (fit : valid m v) : .stored m.regions.size ≠ v.region := by
  intro eq
  have bound := fit.1
  rw [←eq] at bound
  exact Nat.lt_irrefl _ bound

theorem covers.inside (region : x.region = v.region) (lo : v.start ≤ x.start)
    (hi : x.start + x.length ≤ v.start + v.length) (addr : covers x r i) : covers v r i :=
  ⟨region.symm.trans addr.1, Nat.le_trans lo addr.2.1, Nat.lt_of_lt_of_le addr.2.2 hi⟩

/-- A step can change existing bytes, without moving their backing or
    changing allocator, disposal or external-handle state. -/
structure Confined (writes : Addresses) (m n : Memory) : Prop where
  frame : n = {m with regions := n.regions}
  count : n.regions.size = m.regions.size
  extent : ∀ r : ByteRegion, n.regions[r]!.size = m.regions[r]!.size
  outside : ∀ r i, ¬writes r i → n.regions[r]!.data[i]? = m.regions[r]!.data[i]?

theorem Confined.stored_extent (h : Confined w m n) (i : Nat) : n.regions[i]!.size = m.regions[i]!.size :=
  h.extent (.stored i)

theorem Confined.refl : Confined writes m m := ⟨rfl,rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem Confined.weaken (h : Confined l m n) (sub : ∀ r i, l r i → w r i) : Confined w m n :=
  ⟨h.frame,h.count,h.extent,fun r i other => h.outside r i (fun hit => other (sub r i hit))⟩

theorem Confined.trans (a : Confined w m n) (b : Confined w n p) : Confined w m p :=
  ⟨by rw [b.frame,a.frame], b.count.trans a.count, fun r => (b.extent r).trans (a.extent r),
    fun r i h => (b.outside r i h).trans (a.outside r i h)⟩

theorem Confined.valid (h : Confined w m n) (fit : valid m v) : valid n v := by
  exact ⟨ByteRegion.valid_of_size h.count.symm fit.1,by rw [h.extent]; exact fit.2.1,
    by rw [h.frame]; exact fit.2.2⟩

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

theorem replaceBytes {writes : Addresses} {data : ByteArray} (v : ByteView)
    (size : data.size = m.regions[v.region]!.size)
    (kept : ∀ i, ¬writes v.region i → data.data[i]? = m.regions[v.region]!.data[i]?) :
    Confined writes m {m with regions := v.region.set m.regions data} := by
  by_cases fit : v.region.valid m.regions ∧ v.external
  · have eq := ByteRegion.set_self fit.1 fit.2 data
    refine ⟨rfl,ByteRegion.set_size ..,?_,?_⟩
    · intro r
      by_cases e : r = v.region
      · subst r; dsimp only; rw [eq,size]
      · dsimp only; rw [ByteRegion.set_other e]
    · intro r i outside
      by_cases e : r = v.region
      · subst r; dsimp only; rw [eq]; exact kept i outside
      · dsimp only; rw [ByteRegion.set_other e]
  · have eq : v.region.set m.regions data = m.regions := by
      cases key : v.region with
      | immutable _ => rfl
      | stored i =>
        have outside : ¬ i < m.regions.size := by
          simpa [ByteView.external,key,ByteRegion.valid,ByteRegion.stored?] using fit
        simp [ByteRegion.set,Array.set!_eq_setIfInBounds,Array.setIfInBounds,outside]
    rw [eq]
    exact .refl

theorem replaceRegion {data : ByteArray} (v : ByteView)
    (size : data.size = m.regions[v.region]!.size)
    (kept : ∀ i, ¬covers v v.region i → data.data[i]? = m.regions[v.region]!.data[i]?) :
    Confined (covers v) m {m with regions := v.region.set m.regions data} :=
  replaceBytes v size kept

private theorem fits {layout : ByteLayout} (v : ByteView) (room : j + layout.bytes ≤ v.length) :
    Confined (covers v) m (RepeatedStores.writeField v m j word layout) := by
  apply replaceRegion v (extent _ _)
  intro i apart
  apply other
  simp only [covers,true_and] at apart
  omega

theorem field {layout : ByteLayout} (v : ByteView) (_fit : valid m v) (room : j + layout.bytes ≤ v.length) :
    Confined (covers v) m (RepeatedStores.writeField v m j word layout) := fits _ room

theorem store_external (raw : runOp policy s m (.byteStore dst cursor value layout) = .ok out)
    (success : out.ok) : ∃ v, readByteView s dst = .ok v ∧ v.external := by
  obtain ⟨v,view,next⟩ := Result.bind_ok raw
  obtain ⟨_,index,next⟩ := Result.bind_ok next
  obtain ⟨_,read,_⟩ := Result.bind_ok next
  by_cases external : v.external
  · exact ⟨v,view,external⟩
  rw [RepeatedStores.refused_immutable view index read external] at raw
  cases raw; contradiction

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
  have bounds : (addr.toNat + layout.bytes ≤ v.length ∧ word ≤ layout.maxValue) ∧ v.external := by simpa using valid
  rw [RepeatedStores.run_store_field view index read bounds.1.1 bounds.1.2 bounds.2] at raw
  cases raw
  exact fits _ bounds.1.1

/-- The interpreter either commits a complete, in-bounds field or refuses
    with the entire input memory intact. -/
theorem store (view : readByteView s dst = .ok v) (fit : valid m v)
    (index : readArg s cursor = .ok addr) (read : readArg s value = .ok word) :
    ∃ ok n, runOp policy s m (.byteStore dst cursor value layout) = .ok ⟨ok,s,n⟩ ∧
      Confined (covers v) m n := by
  by_cases external : v.external
  rotate_left
  · exact ⟨false,m,RepeatedStores.refused_immutable view index read external,.refl⟩
  by_cases range : addr.toNat + layout.bytes ≤ v.length ∧ word ≤ layout.maxValue
  · exact ⟨true,_,RepeatedStores.run_store_field view index read range.1 range.2 external,field _ fit range.1⟩
  · have bad : (decide (addr.toNat + layout.bytes > v.length) || decide (word > layout.maxValue)) = true := by
      by_cases room : addr.toNat + layout.bytes ≤ v.length
      · have exceeds := UInt64.not_le.mp (fun small => range ⟨room,small⟩)
        simp [exceeds]
      · simp [Nat.lt_of_not_ge room]
    exact ⟨false,m,by simp only [runOp,view,index,read,bind,Except.bind,pure,Except.pure,bad,Bool.true_or,ite_true],.refl⟩

end Vive.Core.Reference.Interleaving
