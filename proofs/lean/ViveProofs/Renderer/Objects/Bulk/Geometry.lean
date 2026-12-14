-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Job
import Vive.Core.Native.ObjectC.Machine.Storage
import ViveProofs.Renderer.Copying.Elements

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core.Native C.Objects C.Objects.Bulk
variable {j : Job} {k : Nat} {m : Memory} {v : View}

@[simp] theorem index_zero (j : Job) : j.index 0 = j.first := by simp [Job.index]

theorem index_succ (j : Job) (k : Nat) : j.index (k+1) = j.index k + 1 := by
  simp [Job.index,←Nat.add_assoc,UInt64.ofNat_add]

theorem index_count (h : j.Fits m) : j.index j.count = j.stop := by
  have := UInt64.lt_iff_toNat_lt.mp h.nonempty
  simp [Job.index,Job.count,show j.first.toNat + (j.stop.toNat-j.first.toNat) = j.stop.toNat by omega]

theorem index_nat (hit : k < j.count) : (j.index k).toNat = j.first.toNat+k := by
  have := j.stop.toNat_lt
  unfold Job.count at hit
  exact ObjectC.narrow (by omega)

theorem index_lt (hit : k < j.count) : j.index k < j.stop := by
  rw [UInt64.lt_iff_toNat_lt,index_nat hit]
  unfold Job.count at hit
  omega

theorem room (e : j.Extent m v) (hit : k < j.count) : j.pos v+(k+1)*j.width ≤ m[v.region]!.size :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right j.width hit) _) e.room

theorem position (e : j.Extent m v) (hit : k < j.count) :
    (v.position (j.index k) j.width).toNat = j.pos v + k*j.width := by
  have bound := e.bound
  have enough := room e hit
  simp only [Job.pos,Nat.succ_mul] at enough
  rw [ObjectC.position, index_nat hit, Nat.add_mul, Job.pos, Nat.add_assoc]
  rw [index_nat hit,Nat.add_mul]
  omega

theorem prefix_zero (h : j.Fits m) : j.prefix m 0 = m := by
  have eq : memcpy m[j.src.region]! m[j.dst.region]! (j.pos j.src) (j.pos j.dst) 0 = m[j.dst.region]! := by
    apply Core.Reference.ObjectCodec.bytesEqual
    intro i
    exact memcpy_out (by omega)
  simp [Job.prefix,Job.output,eq,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]
  simp [getElem!_pos m j.dst.region h.target.region]

theorem destination (h : j.Fits m) : (j.prefix m k)[j.dst.region]? = some (j.output m k) := by
  simp [Job.prefix,Array.set!_eq_setIfInBounds,h.target.region]

theorem advance (h : j.Fits m) : (j.prefix m k).set! j.dst.region (j.output m (k+1)) = j.prefix m (k+1) := by
  simp [Job.prefix,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]

theorem source (h : j.Fits m) (hit : k < j.count) :
    ∃ data, (j.prefix m k)[j.src.region]? = some data ∧ data.size = m[j.src.region]!.size ∧
      ∀ i < j.width, data.data[j.pos j.src+k*j.width+i]? = (m[j.src.region]!).data[j.pos j.src+k*j.width+i]? := by
  by_cases eq : j.src.region = j.dst.region
  · have apart := h.apart eq
    have bound := Nat.mul_le_mul_right j.width (show k+1 ≤ j.count from hit)
    rw [Nat.succ_mul] at bound
    unfold Job.size at apart
    rw [eq]
    refine ⟨_,destination h,memcpy_size,?_⟩
    intro i lt
    exact memcpy_out (by omega)
  · refine ⟨m[j.src.region]!,?_,rfl,fun _ _ => rfl⟩
    simp [Job.prefix,Array.set!_eq_setIfInBounds,Ne.symm eq,h.source.region]
    exact (getElem!_pos m _ h.source.region).symm

theorem extent (r : ObjectC.Resident mem v j.width) (bounds : j.stop.toNat ≤ v.length.toNat)
    (start : j.first.toNat < j.stop.toNat) : j.Extent mem.regions v := by
  refine ⟨r.valid.1,UInt64.le_iff_toNat_le.mpr bounds,?_,r.extent⟩
  have fit : v.start.toNat+v.length.toNat*j.width ≤ mem.regions[v.region]!.size := by
    simpa only [Core.Reference.ByteView.extent_eq,ObjectC.logical] using r.valid.2.1
  have upto := Nat.mul_le_mul_right j.width bounds
  unfold Job.pos Job.size Job.count
  rw [Nat.add_assoc,←Nat.add_mul,show j.first.toNat+(j.stop.toNat-j.first.toNat) = j.stop.toNat by omega]
  omega

/-- The gate compares absolute addresses. Within one allocation,
    subtracting its common base gives separation of the two offsets. -/
theorem fits (accept : j.accepts base)
    (source : ObjectC.Resident mem j.src j.width) (target : ObjectC.Resident mem j.dst j.width) :
    j.Fits mem.regions := by
  simp only [Job.accepts,Vive.C.Copying.fits,Bool.and_eq_true,decide_eq_true_eq] at accept
  obtain ⟨⟨⟨⟨step,d⟩,s⟩,_⟩,separate⟩ := accept
  refine ⟨UInt64.lt_iff_toNat_lt.mpr step,extent source s step,extent target d step,?_⟩
  intro same
  unfold Job.address at separate
  rw [same] at separate
  omega

end ViveProofs.Renderer.Objects.Bulk
