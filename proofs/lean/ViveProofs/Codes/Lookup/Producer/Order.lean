-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Producer.Entry

/-! Length and most-significant-first words give a total order
    within each bucket. Its equality identifies the complete byte
    sequence because the overlapping final word ends at the last byte. -/
namespace ViveProofs.Codes.Lookup.Producer
open Vive.Surface.Frame.CodeLookup
open Vive.Surface.Frame.CodeLookup.Packing (Item Entry)
open Packing (before)

theorem transitive (a b c : Entry) : before a b → before b c → before a c := Std.TransOrd.isLE_trans

theorem total (a b : Entry) : before a b || before b a := by
  unfold before
  rw [Std.OrientedOrd.eq_swap (a:=b.key) (b:=a.key)]
  cases compare a.key b.key <;> rfl

theorem ordered (xs : List Entry) : (xs.mergeSort before).Pairwise (fun a b => before a b) :=
  List.sorted_mergeSort transitive total xs

theorem not_greater (h : before a b) : compare a.key b.key ≠ .gt := by
  intro bad
  simp [before,bad,Ordering.isLE] at h

theorem not_less (h : before b a) : compare a.key b.key ≠ .lt := by
  intro bad
  apply not_greater h
  rw [Std.OrientedOrd.eq_swap,bad]; rfl

end ViveProofs.Codes.Lookup.Producer
