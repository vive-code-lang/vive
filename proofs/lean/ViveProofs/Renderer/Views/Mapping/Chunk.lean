-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Window
import Vive.Core.Native.Transfers.Separation.Views

/-! When the source and destination ranges are separate, storing
    the next packed field in its original byte order performs
    exactly the corresponding sequence of disjoint byte transfers. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive Core Core.Reference
open Interleaving (Confined covers valid)
open Library.Bytes (byte)
abbrev Separate := Core.Native.Transfers.Separation.Apart
open C.Views.Copy (Sequence)
variable {m : Memory} {u v : ByteView} {l : ByteLayout} {i k : Nat} {j : C.Views.Mapping.Job}

private theorem boundedWrite (fit : valid m v) (end_ : i+k ≤ v.length) :
    Confined (covers v) m (partialField m v i l x k) := by
  induction k with
  | zero => rw [noField fit.1]; exact .refl
  | succ n ih =>
    have h := ih (by omega)
    rw [←moreField fit.1]
    exact h.trans (Library.Bytes.confined (h.valid fit) _ (by omega) _)

private theorem original (edit : Confined (covers v) m out) (apart : Separate u v) (lt : i < u.length) :
    byte out u i = byte m u i := by
  have keep := edit.outside u.region (u.start+i) (apart _ _ ⟨rfl,by omega,by omega⟩)
  unfold byte
  rw [Library.Bytes.data_read,Library.Bytes.data_read]
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at keep ⊢
  rw [keep]

theorem append {j : C.Views.Copy.Job} (a : Sequence j i k left mid) (b : Sequence j (i+k) n mid right) :
    Sequence j i (k+n) left right := by
  induction a with
  | done => simpa using b
  | next load store more ih =>
    rw [Nat.succ_add]
    exact .next load store (ih (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using b))

variable (span : Window j u v m) (apart : Separate u v) (src : i+l.bytes ≤ u.length) (dst : i+l.bytes ≤ v.length)
include span apart src dst in
private theorem chunk (n : Nat) (inside : n ≤ l.bytes) :
    Sequence j.toJob i n m.regions (partialField m v i l (u.wordAt m i l) n).regions := by
  let value := u.wordAt m i l
  have width := (ByteIO.width l).1
  have vi := span.input.nonempty (by omega : i < u.length)
  have vo := span.output.nonempty (by omega : i < v.length)
  induction n with
  | zero => rw [noField vo.1]; exact .done
  | succ k ih =>
    let seen := partialField m v i l value k
    let x := lane l value k
    have before := ih (by omega)
    have effect : Confined (covers v) m seen := boundedWrite vo (by omega)
    have round := offset span.source (by omega : i+k ≤ u.length)
    have input := span.source.read (effect.valid vi) (by rw [round]; omega : (i+k).toUInt64.toNat < u.length)
    have out := span.dest.store (effect.valid vo) (by rw [round]; omega : (i+k).toUInt64.toNat < v.length) x
    have recent : x = byte m u (i+k) := by
      simpa [x,lane,value,byte,Nat.add_assoc] using CopyBytes.lane_roundtrip u m i k l inside
    rw [round,original effect apart (by omega),←recent] at input
    unfold seen x at out
    rw [round,moreField vo.1] at out
    exact append before (.next input out .done)

include span apart src dst in
theorem copiedField : Sequence j.toJob i l.bytes m.regions (RepeatedStores.writeField v m i (u.wordAt m i l) l).regions :=
  chunk span apart src dst _ (Nat.le_refl _)

private theorem executed {j : C.Views.Copy.Job} (h : Sequence j i n left right) (prev : Option UInt8) :
    ∃ v, j.bytes i.toUInt64 n ⟨left,prev⟩ = some v ∧ v.heap = right := by
  induction h generalizing prev with
  | done => exact ⟨_,rfl,rfl⟩
  | next read write tail ih =>
    obtain ⟨v,end_,he⟩ := ih (some _)
    refine ⟨v,?_,he⟩
    simpa [C.Views.Copy.Job.bytes,read,write] using end_

theorem copied {j : C.Views.Copy.Job} (h : Sequence j 0 j.count.toNat left right) :
    (j.copy left).map (·.heap) = some right := by
  obtain ⟨v,all_,eq⟩ := executed h none
  change j.copy left = some v at all_
  simp [all_,eq]

end ViveProofs.Renderer.Views.Mapping
