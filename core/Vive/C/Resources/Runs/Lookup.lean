-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Runs.Writer
import Vive.C.Resources.Runs.Parser

/-! A singleton query tests its physical index before the first
occupancy read. Each visited interval either contains the slot,
precedes it, or terminates the ordered search. -/
namespace Vive.C.Resources.Runs

open Metadata (Bytes Order)

theorem scans (known : Stored f j rs) (order : sorted rs) :
    scan f i (i+1) j rs.length = rs.any (·.contains i) := by
  induction rs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨forward,tail⟩ := List.pairwise_cons.mp order
    simp only [List.length_cons,scan,known.head,List.any_cons]
    by_cases later : x.lo.toNat ≥ i+1
    · have outside (y : Interval) (more : x.lo.toNat ≤ y.lo.toNat) : y.contains i = false := by
        simp [Interval.contains,show ¬y.lo.toNat ≤ i by omega]
      have missed : xs.any (·.contains i) = false := List.any_eq_false.mpr fun y h => by
        rw [outside y (forward y h)]
        decide
      simp [later,missed,outside x (Nat.le_refl _)]
    by_cases has : x.hi.toNat > i
    · have low : x.lo.toNat ≤ i := by omega
      have top : i+1 ≤ x.hi.toNat := by omega
      simp [later,has,Interval.contains,low,top]
    · simp [later,has,Interval.contains,ih known.tail tail]

theorem select (valid : Encodes order cap m im) (fits : cap < 2^64) (i : Nat) :
    expected.has order m cap i = (i < cap && im.live i) := by
  by_cases in_ : i < cap
  case neg => simp [Library.has,in_]
  have hi : (i.toUInt64+expected.after_.toUInt64).toNat = i+1 := by
    rw [UInt64.toNat_add]
    change (i%2^64+1)%2^64 = _
    omega
  have ne : i+1 ≠ i := by omega
  simp only [Library.has,in_,hi,ne,↓reduceIte,decide_true,Bool.true_and]
  cases valid with
  | flags out bits =>
    have notag : expected.tag.eval cap m = 0 := by
      simp [Tag.eval,expected,show ¬(cap ≥ 49 ∧ (m 0).toNat ≥ 2) by omega]
    simp [Image.live,notag,bits i in_]
  | @runs xs floor_ size_ tag held ordered =>
    have yes : expected.tag.eval cap m = xs.length+1 := by
      simp [Tag.eval,expected,tag,floor_]
      omega
    simp only [yes,Nat.add_sub_cancel,Image.live]
    exact scans held ordered

def mask (f : Library) (order : Order) (m : Bytes) (cap : Nat) :=
  (List.range cap).map (f.has order m cap)

theorem exact_mask (valid : Encodes order cap bytes im) (fits : cap < 2^64) :
    mask expected order bytes cap = im.mask cap := by
  apply List.map_congr_left
  intro k hk
  simp [select valid fits,List.mem_range.mp hk]

theorem linked_write (rt : checked header) (room : 49 ≤ cap) (legal : xs.length ≤ 3) (order_ : sorted xs)
    (fits : cap < 2^64) :
    (parse header).map (fun f => f.has order (f.write order bytes xs) cap i) =
      some (i < cap && xs.any (·.contains i)) := by
  rw [parsed rt]
  exact congrArg some (select (stores room legal order_) fits i)

end Vive.C.Resources.Runs
