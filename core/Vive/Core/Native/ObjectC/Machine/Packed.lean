-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Integers

namespace Vive.Core.Native.ObjectC.Machine
open Reference

/-- Each leaf carries the logical value in its normalized physical
    representation. Padding is outside the image. -/
def Leaf (t : Ty) (v : Value) (raw : UInt64) :=
  ObjectCodec.Carrier v raw ∧ ∀ k, stage (.scalar t) = some k → Normal k raw

abbrev Packed (data : ByteArray) := ObjectCodec.Image Leaf (ObjectCodec.fetch data)

theorem Packed.raw (h : Packed data s off v) : ObjectCodec.Image ObjectCodec.Pattern (ObjectCodec.fetch data) s off v :=
  h.weaken (fun _ _ _ item => item.1)

private theorem valueAt {xs : List (ObjectShape × Nat)} {i : Nat} (h : i < xs.length) :
    ∃ a, xs[i]? = some a := ⟨_,getElem?_pos xs i h⟩

theorem Packed.discard (h : Packed data s off v) : release v m = m := by
  induction h with
  | scalar h _ => cases h.1 <;> simp [release]
  | fields _ len _ ih =>
    rw [release]
    apply List.foldrRecOn (motive := fun x : Memory => x = m)
    · rfl
    · intro v state item member
      subst v
      obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp member
      have bounds := (List.getElem?_eq_some_iff.mp pos).1
      rw [len] at bounds
      obtain ⟨a,found⟩ := valueAt bounds
      cases a
      exact ih _ _ _ (ObjectCodec.paired.mpr ⟨i,found,pos⟩)

end Vive.Core.Native.ObjectC.Machine
