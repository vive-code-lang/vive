-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model

/-! An edit of a borrowed window determines its entire
    final memory. The canonical result writes the specified
    bytes in increasing offset order, including zero writes
    for an empty descriptor. -/
namespace Vive.Core.Reference.Library.Bytes

open Interleaving (valid Confined)

private theorem revert_ (h : Confined w m n) : Confined w n m :=
  ⟨by rw [h.frame],h.count.symm,fun i => (h.extent i).symm,fun i j out => (h.outside i j out).symm⟩
theorem Edited.unique (a : Edited v m n f) (b : Edited v m p f) : n=p :=
  (show Edited v p n (byte p v) from
    ⟨(revert_ b.confined).trans a.confined,fun i h => (a.atIndex i h).trans (b.atIndex i h).symm⟩).unchanged

private def set (v : ByteView) (m : Memory) (f : Nat → UInt8) : Nat → Memory
  | 0 => m
  | n+1 => write (set v m f n) v n (f n)
def paint (v : ByteView) (m : Memory) (f : Nat → UInt8) := set v m f v.length
private theorem stage (h : Backed m v) (f : Nat → UInt8) (le : n ≤ v.length) :
    Edited v m (set v m f n) (fun i => if i<n then f i else byte m v i) := by
  induction n with
  | zero => exact Edited.same ..
  | succ n ih =>
    have k := (ih (by omega)).write (h.nonempty le) le (f n)
    apply k.agrees
    intro j _
    by_cases e : j=n
    · subst j; simp
    · have k : (j<n+1) = (j<n) := propext (by omega)
      simp only [e,↓reduceIte,k]

theorem painted (h : Backed m v) (f : Nat → UInt8) : Edited v m (paint v m f) f :=
  (stage h f (Nat.le_refl _)).agrees (fun _ t => if_pos t)


/-- The byte-at-a-time and array implementations of an edit coincide. -/
theorem paint_array (present : v.region < m.regions.size) (f : Nat → UInt8) :
    paint v m f = {m with regions := m.regions.set! v.region (CopyBytes.writeBytes m.regions[v.region]! v.start f v.length)} := by
  have stage_ (n : Nat) : set v m f n = {m with regions := m.regions.set! v.region (CopyBytes.writeBytes m.regions[v.region]! v.start f n)} := by
    induction n with
    | zero =>
      simp [set,CopyBytes.writeBytes,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        Array.set!_eq_setIfInBounds,Array.setIfInBounds,present]
    | succ n ih =>
      rw [set,ih]
      simp [write,RepeatedStores.writeField,ByteLayout.bytes,ByteLayout.shiftAt,ByteLayout.bigEndian,
        CopyBytes.writeBytes,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.set!_eq_setIfInBounds,present]
  exact stage_ _

end Vive.Core.Reference.Library.Bytes
