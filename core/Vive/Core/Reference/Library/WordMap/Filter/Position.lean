-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Cursor

/-! Live filters have a representable last index. During the initial
    backward search only occupied buckets above the cut are skipped. -/
namespace Vive.Core.Reference.Library.WordMap.Filter.Cursor
variable {K : Type} [KeyForm K] {x : Cursor K}
private theorem holes (xs : List (Option α)) (h : j+1<(SetScan.first xs).1) : xs[j]?.join=none := by
  induction xs generalizing j with
  | nil => simp [SetScan.first] at h
  | cons v vs ih =>
    cases v
    · cases j
      · rfl
      · apply ih
        simp only [SetScan.first] at h;omega
    · simp [SetScan.first] at h
theorem blank (h : x.live) (lo : x.rank≤i) (hi : i<x.index) : x.t.at? (x.place i)=none := by
  have b := bounds h
  have step : i-x.rank+1<x.hit.1 := by unfold index at hi;omega
  have a := holes x.rest step
  rw [rest,List.getElem?_drop,Nat.add_sub_of_le lo,get (cutOK h).1 (by omega)] at a
  exact a
theorem offset (h : x.live) (le : i≤x.index) : x.place i<x.t.width :=
  after_lt (cutOK h).1 (Nat.lt_of_le_of_lt le (bounds h).2)
theorem border (h : x.live) : mask x.t.width=(x.t.width-1).toUInt64 :=
  (UInt64.ofNat_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt (bounds h).2))).symm
theorem starting (h : x.live) : IR.Cmp.lt.eval (mask x.t.width) x.begin_.toUInt64=x.start.isNone := by
  have fit := x.valid.layout.fits
  have limit : x.t.width-1<2^64 := by omega
  have start := offset h (bounds h).1
  have inside : x.place x.rank<2^64 := by omega
  rw [border h,begin_];cases x.start <;>
    simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit,
      UInt64.toNat_ofNat_of_lt' limit,UInt64.toNat_ofNat_of_lt' inside] <;> omega
theorem backward (v : Layout n) (hi : i<n) (nz : 0<i) :
    ((i.toUInt64-1) &&& mask n)=(i-1).toUInt64 := by
  rcases v with e|⟨b,e,cap,fit⟩
  · omega
  apply UInt64.toNat_inj.mp
  have dec : i.toUInt64-1=(i-1).toUInt64 := (UInt64.ofNat_sub nz).symm
  have m : mask n=(n-1).toUInt64 := (UInt64.ofNat_sub (show 1≤n by omega)).symm
  rw [dec,m,UInt64.toNat_and,UInt64.toNat_ofNat_of_lt' (show i-1 < 2^64 by omega),
    UInt64.toNat_ofNat_of_lt' (show n-1 < 2^64 by omega)]
  have kept : (i-1) &&& (n-1) = (i-1)%n := by rw [e,Nat.and_two_pow_sub_one_eq_mod]
  rw [kept,Nat.mod_eq_of_lt (by omega)]
theorem forward (h : x.live) (le : i≤x.index) :
    next x.t.width (x.place i)=x.place (i+1) := by
  have hi := (bounds h).2
  have cut := (cutOK h).1
  unfold Cycle.next place after;split <;> split <;> split <;> omega
end Vive.Core.Reference.Library.WordMap.Filter.Cursor
