-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Model

/-! Each converted output field equals the scalar result on
    its original input field. Writing a later field preserves
    every earlier result and every byte outside the output. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Rows
open Reference Reference.Library

open Interleaving (covers Confined)
open ByteIO.Field (window)
private theorem sameWord (h : Confined (covers w) m n) (separate : apart (window v i l) w) :
    v.wordAt n i l=v.wordAt m i l := by
  apply UInt64.toNat_inj.mp
  rw [ByteIO.Field.decode,ByteIO.Field.decode]
  apply Endian.congr_decode
  intro j lt
  let f := window v i l
  have inside : covers f f.region (f.start+j) := ⟨rfl,by omega,by change _<f.start+l.bytes;omega⟩
  have e := h.outside _ _ (separate _ _ inside)
  change Bytes.byte n f j=Bytes.byte m f j
  simp only [Bytes.byte,Bytes.data_read,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at *;rw [e]
namespace Windows
variable (r : Windows) {f : Format}
private theorem backed (h : Confined (covers r.dst) r.mem m) : Bytes.Backed m r.dst :=
  r.dstLive.imp_right h.valid
theorem confined (ok : r.ready f) (inside : k≤r.count f) : Confined (covers r.dst) r.mem (r.image f k) := by
  induction k with
  | zero => exact .refl
  | succ i ih =>
    have hit := ih (by omega)
    have fit := r.output f ok inside
    have one : f.write.bytes>0 := by cases f <;> first | exact (by decide : 0<2) | exact (by decide : 0<4)
    have live := (r.backed hit).nonempty (i:=0) (by omega)
    exact hit.trans (Interleaving.field r.dst live fit)
theorem original (ok : r.ready f) (hit : i<r.count f) :
    r.src.wordAt (r.image f i) (i*f.input) f.read = r.number f i := by
  apply sameWord (r.confined ok (Nat.le_of_lt hit))
  have fit := r.input f ok hit
  intro reg j prev
  apply r.separate
  unfold covers window at prev
  exact ⟨prev.1,by have := prev.2.1; dsimp at this;omega,by have := prev.2.2;dsimp at this;omega⟩
private theorem one_ (ok : r.ready f) (hit : i<r.count f) :
    r.dst.wordAt (r.image f (i+1)) (i*f.output) f.write=r.convert f i :=
  ByteIO.Field.read_after_write (r.backed (r.confined ok (Nat.le_of_lt hit))) _ (r.output f ok hit) (f.stored _)
private theorem other (ok : r.ready f) (hit : i<k) (limit : k<r.count f) :
    r.dst.wordAt (r.image f (k+1)) (i*f.output) f.write=r.dst.wordAt (r.image f k) (i*f.output) f.write := by
  have e := ByteIO.Field.edit (r.backed (r.confined ok (Nat.le_of_lt limit))) (k*f.output) (r.output f ok limit) (r.convert f k)
  apply sameWord e.confined
  intro reg j a b
  have end_ : i*f.output+f.write.bytes≤k*f.output := by
    rw [Format.write_width,←Nat.succ_mul];exact Nat.mul_le_mul_right _ hit
  have left := a.2.2;have right := b.2.1;dsimp [window] at *;omega
theorem converted (ok : r.ready f) (limit : k≤r.count f) (hit : i<k) :
    r.dst.wordAt (r.image f k) (i*f.output) f.write=r.convert f i := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    by_cases eq : i=k
    · subst i;exact one_ r ok limit
    · rw [other r ok (by omega) limit];exact ih (by omega) (by omega)
theorem output_map (ok : r.ready f) :
    Confined (covers r.dst) r.mem (r.final f) ∧
      ∀ i<r.count f,r.dst.wordAt (r.final f) (i*f.output) f.write=(f.fn (r.src.wordAt r.mem (i*f.input) f.read)).toUInt64 := by
  rw [final,if_pos ok]
  exact ⟨r.confined ok (Nat.le_refl _),fun _ h=>r.converted ok (Nat.le_refl _) h⟩
end Windows
end Numbers.Rows

end ViveProofs.Libraries.Authored
