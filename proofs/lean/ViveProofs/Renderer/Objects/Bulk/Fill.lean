-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Fill
import Vive.Core.Native.ObjectC.Assignment
import ViveProofs.Renderer.Objects.Bulk.FillRuntime

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core Native C.Objects C.Objects.Bulk
open C.Objects.Machine (object env)
open Reference.ObjectCodec
variable {j : Job} {s : ObjectShape} {m : C.Objects.Memory} {g : Guard} {b : UInt8}

private theorem selected (accept : j.fillByte fold buf = some b) :
    j.first.toNat < j.stop.toNat ∧ j.stop.toNat ≤ j.dst.length.toNat ∧
      ∀ i < j.width, buf[i]! = b := by
  simp [Job.fillByte,guard,Vive.C.Copying.fits,List.all_eq_true] at accept
  split at accept <;> try contradiction
  rename_i fit
  split at accept <;> try contradiction
  rename_i bytes
  cases accept
  exact ⟨fit.1.1,fit.1.2,bytes.2⟩

theorem fill_fits (accept : j.fillByte fold buf = some b) (target : ObjectC.Resident mem j.dst j.width) :
    j.FillFits mem.regions := by
  obtain ⟨step,d,_⟩ := selected accept
  exact ⟨UInt64.lt_iff_toNat_lt.mpr step,extent target d step⟩

theorem fill_count (h : j.FillFits m) : j.index j.count = j.stop := by
  have := UInt64.lt_iff_toNat_lt.mp h.nonempty
  simp [Job.index,Job.count,show j.first.toNat+(j.stop.toNat-j.first.toNat) = j.stop.toNat by omega]

theorem fill_zero (h : j.FillFits m) : j.fill m b 0 = m := by
  have eq : memcpy (j.repeated b) m[j.dst.region]! 0 (j.pos j.dst) 0 = m[j.dst.region]! := by
    apply bytesEqual
    intro i
    exact memcpy_out (by omega)
  simp [Job.fill,Job.fillOutput,eq,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]
  simp [getElem!_pos m j.dst.region h.target.region]

/-- At each index the guarded byte pattern is exactly the initialized
    representation the C assignment supplies to the checked store. -/
theorem step_fill (ok : ObjectC.Printable s) (plain : s.bytePlain)
    (h : j.FillFits m) (hit : k < j.count) (width : s.layout.size = j.width)
    (idx : (env vars cells base).word g.index = some (j.index k))
    (view : Machine.descriptor vars cells g.view = some j.dst)
    (read : (env vars cells base).bytes tmp (ObjectC.stage s) = some buf)
    (image : ObjectC.ImageAt s item buf) (accept : j.fillByte fold buf = some b) :
    object vars cells base (j.fill m b k)
      (.write tmp g s.layout.size (ObjectC.stage s) (ObjectC.block s).moves yes) =
        some ⟨yes,cells,j.fill m b (k+1)⟩ := by
  let pos := j.pos j.dst+k*j.width
  have fit : pos+s.layout.size ≤ (j.fillOutput m b k).size := by
    simpa [width,Job.fillOutput,pos,Nat.succ_mul,Nat.add_assoc] using room h.target hit
  have upto : (k+1)*j.width ≤ j.size := Nat.mul_le_mul_right _ hit
  have uniform := (selected accept).2.2
  have pattern : Image Pattern (fetch (j.repeated b)) s (k*j.width) item := by
    apply image.2.move ok.1
    intro i part x old
    have := part.inside
    have seen := (fetch_iff.mp old).2
    rw [Nat.zero_add,uniform i (by omega)] at seen
    rw [Nat.succ_mul] at upto
    simp [fetch,Job.repeated,seen,show k*j.width+i < j.size by omega]
  have step_ : Update Pattern s pos item (j.fillOutput m b k) (j.fillOutput m b (k+1)) := by
    simp only [pos,Job.fillOutput,←width]
    exact Copying.prefix_update ok.1 plain (by simpa [width,Job.repeated,ByteArray.size] using upto)
      (by rw [width]; exact room h.target hit) (by simpa [width] using pattern)
  have write := (encode_iff ok.1 (image.2.forget 0) fit).mpr step_
  have addr : (j.dst.position (j.index k) s.layout.size).toNat = pos := by
    rw [width,position h.target hit]
  have inside : ¬j.index k ≥ j.dst.length := by
    have := UInt64.lt_iff_toNat_lt.mp (index_lt hit)
    have := UInt64.le_iff_toNat_le.mp h.target.limit
    rw [GE.ge,UInt64.le_iff_toNat_le]; omega
  have dest : (j.fill m b k)[j.dst.region]? = some (j.fillOutput m b k) := by
    simp [Job.fill,Array.set!_eq_setIfInBounds,h.target.region]
  have next : (j.fill m b k).set! j.dst.region (j.fillOutput m b (k+1)) = j.fill m b (k+1) := by
    simp [Job.fill,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]
  change (env vars cells base).descriptor g.view = _ at view
  simp only [object,Command.exec,view,idx,C.Objects.write,if_neg inside,addr,read,
    dest,bind,pure,Option.bind,ObjectC.store_exec ok.1 image.1 fit image.2,write,
    save,Machine.publish,Machine.install,next]

end ViveProofs.Renderer.Objects.Bulk
