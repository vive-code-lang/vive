-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Location

namespace Vive.Core.Native.ObjectC.Locals
open Reference Reference.ObjectCodec
open Machine (bits Normal Packed)
open C.Objects (Storage memcpy buffer)
open C.Objects.Machine (Loan ctype)
variable {p : Loan} {raw : UInt64}

private theorem restored {k : Storage} (norm : Normal k raw) : bits k (low raw k.width) = raw := by
  cases k with
  | flag => rcases norm.bits with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  | integer r =>
    have shape := decoded r raw
    have eq : intWord (r.decode raw) = raw := by simpa only [Normal,ctype,interpreted] using norm
    have round := integer r _ shape.1 shape.2
    rw [eq] at round
    simp only [bits,ctype,interpreted,Storage.width,round,eq]

theorem carry (form : Packed data (.scalar ty) pos v) (sel : stage (.scalar ty) = some k) :
    Carrier v (bits k (C.Objects.load data pos (ObjectShape.scalar ty).layout.size)) := by
  cases form with
  | @scalar _ _ raw _ leaf bytes =>
    rw [load_gather]
    have eq : gather data pos (ObjectShape.scalar ty).layout.size = low raw (ObjectShape.scalar ty).layout.size :=
      (word_eq _ _ _ (fun i hi => (fetch_iff.mp (bytes i hi)).2)).trans (joined _ _ (size_le ty))
    rw [eq,stageWidth sel,restored (leaf.2 _ sel)]
    exact leaf.1
  | fields comp _ _ => cases comp

theorem materializeAt (image : Packed data t off v) (shape : aligned t) (fit : off+t.layout.size ≤ data.size) :
    Machine.Holds req base m (target t) v (C.Objects.Locals.copyAt (stage t) data off t.layout.size) := by
  cases h : stage t with
  | none =>
    simp only [target,h,Option.map_none,Option.getD_none,C.Objects.Locals.copyAt]
    refine .packed (by simp) (image.move shape ?_)
    intro i hi b old
    have small := hi.inside.2
    simp only [Nat.zero_add] at small
    exact (C.Objects.memcpy_in small (by omega) (by simpa using small)).trans old
  | some k =>
    simp only [target,h,Option.map_some',Option.getD_some,C.Objects.Locals.copyAt]
    cases t <;> try contradiction
    exact .number (carry image h) (Machine.normalized _ _)

theorem materialize (image : Packed p.captured t p.off v) (shape : aligned t) (fit : p.off+t.layout.size ≤ p.captured.size) :
    Machine.Holds req base m (target t) v (C.Objects.Locals.copy (stage t) p t.layout.size) :=
  materializeAt image shape fit

end Vive.Core.Native.ObjectC.Locals
