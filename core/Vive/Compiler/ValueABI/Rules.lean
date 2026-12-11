-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Shape
import Vive.Compiler.ValueABI.Contracts

/-! A package entry uses a flat list of guarded word contracts. The
list enforces precisely the same recursive type as the direct worker's
branching preflight. Each enclosing constructor adds one tag condition. -/
namespace Vive.Compiler.ValueABI
open Package (WordContract)
open Contracts


private def ordinal (n : Nat) : Domain := .interval 0 ↑(n-1)

private theorem ordinal_ok (limit : k ≤ 2^64) : representable (ordinal k) := by
  simp [ordinal,representable,Surface.NumericDomain.lower,Surface.NumericDomain.upper]
  omega

private theorem ordinal_iff (limit : 0 < k) : fits (ordinal k) x ↔ x.toNat < k := by
  simp [ordinal,fits,decode,Surface.NumericDomain.lower,Surface.NumericDomain.upper]
  omega

private def pad (edge : String) (gs : Guards) (start : Nat) : Nat → List WordContract
  | 0 => []
  | n+1 => interval edge gs start (ordinal 1) :: pad edge gs (start+1) n

private theorem pad_iff (n : Nat) :
    satisfy w (pad edge gs i n) ↔ (active w gs → padding w i n) := by
  induction n generalizing i with
  | zero => simp [pad,padding]
  | succ n ih =>
    rw [pad,satisfy_cons,ih]
    have first : holds w (interval edge gs i (ordinal 1)) ↔ (active w gs → w i = 0) := by
      apply imp_congr_right
      intro _
      rw [interval_iff (ordinal_ok (by decide)), ordinal_iff (by decide)]
      simp [← UInt64.toNat_inj,interval]
    rw [first, padding_succ,forall_and]

private theorem pad_ok (hg : guardBounds n gs) (end_ : i+k ≤ n) : within n (pad edge gs i k) := by
  induction k generalizing i with
  | zero => exact within_nil
  | succ k ih =>
    simp only [pad, within_cons]
    refine ⟨?_,ih (by omega)⟩
    simp [wellFormed,interval,ordinal,Surface.NumericDomain.lower,Surface.NumericDomain.upper,hg]
    omega

mutual
  def Shape.ranges (edge : String) (gs : Guards) (start : Nat) : Shape → List WordContract
    | .empty => []
    | .scalar d => bound edge gs start d
    | .product a b => a.ranges edge gs start ++ b.ranges edge gs (start + a.width)
    | .variant arms => bound edge gs start (ordinal arms.count) ++ arms.ranges edge gs start 0 arms.width
  termination_by s => 2 * sizeOf s
  decreasing_by all_goals simp_wf <;> omega

  def Shape.armRanges (edge : String) (gs : Guards) (i tag width : Nat) (a : Shape) : List WordContract :=
    let selected := gs ++ [(i,tag)]
    a.ranges edge selected (i+1) ++ pad edge selected (i+1+a.width) (width-a.width)
  termination_by 2 * sizeOf a + 1
  decreasing_by all_goals simp_wf <;> omega

  def Arms.ranges (edge : String) (gs : Guards) (i first width : Nat) : Arms → List WordContract
    | .last a => a.armRanges edge gs i first width
    | .more a tail => a.armRanges edge gs i first width ++ tail.ranges edge gs i (first+1) width
  termination_by s => 2 * sizeOf s
  decreasing_by all_goals simp_wf <;> omega
end

mutual
  theorem Shape.ranges_iff (s : Shape) (good : s.valid) :
      satisfy w (s.ranges edge gs i) ↔ (active w gs → s.legal w i) := by
    match s with
    | .empty => simp [Shape.ranges, Shape.legal]
    | .scalar _ => rw [Shape.ranges,Shape.legal]; exact bound_iff good
    | .product a b =>
      rw [Shape.ranges, satisfy_append, a.ranges_iff good.1,b.ranges_iff good.2, Shape.legal,forall_and]
    | .variant as =>
      rw [Shape.ranges, satisfy_append, bound_iff (ordinal_ok good.1),ordinal_iff as.positive,
        as.ranges_iff (first := 0) (width := as.width) good.2 (by simpa using good.1), Shape.legal]
      simp only [Nat.zero_le,true_implies,Nat.zero_add]
      exact ⟨fun ⟨b,h⟩ g => h g (b g),fun h => ⟨fun g => by simpa using (as.inBounds (h g)).2,fun g _ => h g⟩⟩
  termination_by 2 * sizeOf s
  decreasing_by all_goals simp_wf <;> omega

  theorem Shape.armRanges_iff {width : Nat} (s : Shape) (good : s.valid) (tagBound : tag < 2^64) :
      satisfy w (s.armRanges edge gs i tag width) ↔ (active w gs → (w i).toNat = tag →
        s.legal w (i+1) ∧ padding w (i+1+s.width) (width-s.width)) := by
    rw [Shape.armRanges, satisfy_append, s.ranges_iff good,pad_iff,active_more tagBound]
    exact ⟨fun ⟨l,r⟩ x y => ⟨l ⟨x,y⟩,r ⟨x,y⟩⟩,fun h => ⟨fun x => (h x.1 x.2).1,fun x => (h x.1 x.2).2⟩⟩
  termination_by 2 * sizeOf s + 1
  decreasing_by all_goals simp_wf <;> omega

  theorem Arms.ranges_iff {width : Nat} (as : Arms) (good : as.valid) (size : first + as.count ≤ 2^64) :
      satisfy w (as.ranges edge gs i first width) ↔ (active w gs →
        first ≤ (w i).toNat → (w i).toNat < first+as.count → as.legal w (i+1) width (w i).toNat first) := by
    have limit := as.positive
    match as with
    | .last a =>
      simp only [Arms.ranges,Arms.count,Arms.legal, a.armRanges_iff (tag := first) good (by omega)]
      exact ⟨fun h g lo hi => ⟨by omega,h g (by omega)⟩, fun h g tag => (h g (by omega) (by omega)).2⟩
    | .more a tail =>
      simp only [Arms.count] at size limit
      rw [Arms.ranges, satisfy_append, a.armRanges_iff (tag := first) good.1 (by omega),tail.ranges_iff (first := first+1) good.2 (by omega)]
      simp only [Arms.legal,Arms.count]
      by_cases h : (w i).toNat = first
      · simp [h,limit,show ¬first+1 ≤ first by omega]
      · simp only [h,if_false,false_implies,implies_true,true_and]
        exact ⟨fun h g l u => h g (by omega) (by omega),fun h g l u => h g (by omega) (by omega)⟩
  termination_by 2 * sizeOf as
  decreasing_by all_goals simp_wf <;> omega
end

mutual
  theorem Shape.ranges_ok (s : Shape) (good : s.valid) (guards : guardBounds n gs) (end_ : i+s.width ≤ n) :
      within n (s.ranges edge gs i) := by
    match s with
    | .empty => rw [Shape.ranges]; exact within_nil
    | .scalar d =>
      simp only [Shape.width] at end_
      rw [Shape.ranges]
      exact bound_ok good (by omega) guards
    | .product a b =>
      simp only [Shape.width] at end_
      rw [Shape.ranges,within_append]
      exact ⟨a.ranges_ok good.1 guards (by omega), b.ranges_ok good.2 guards (by omega)⟩
    | .variant as =>
      simp only [Shape.width] at end_
      rw [Shape.ranges,within_append]
      exact ⟨bound_ok (ordinal_ok good.1) (by omega) guards,
        as.ranges_ok (first := 0) (width := as.width) good.2 guards (by simpa using good.1) (by omega) (by omega)⟩
  termination_by 2 * sizeOf s
  decreasing_by all_goals simp_wf <;> omega

  theorem Shape.armRanges_ok {width : Nat} (s : Shape) (good : s.valid) (guards : guardBounds n gs)
      (tag : first < 2^64) (size : s.width ≤ width) (end_ : i+1+width ≤ n) :
      within n (s.armRanges edge gs i first width) := by
    rw [Shape.armRanges,within_append]
    have hg := guardBounds_more guards (show i < n by omega) tag
    exact ⟨s.ranges_ok good hg (by omega),pad_ok hg (by omega)⟩
  termination_by 2 * sizeOf s + 1
  decreasing_by all_goals simp_wf <;> omega

  theorem Arms.ranges_ok {width : Nat} (as : Arms) (good : as.valid) (guards : guardBounds n gs)
      (tags : first+as.count ≤ 2^64) (fits_ : as.width ≤ width) (end_ : i+1+width ≤ n) :
      within n (as.ranges edge gs i first width) := by
    match as with
    | .last a =>
      simp only [Arms.width,Arms.count] at fits_ tags
      rw [Arms.ranges]
      exact a.armRanges_ok good guards (by omega) fits_ end_
    | .more a tail =>
      simp only [Arms.width,Arms.count] at fits_ tags
      rw [Arms.ranges,within_append]
      exact ⟨a.armRanges_ok good.1 guards (by omega) (by omega) end_,
        tail.ranges_ok good.2 guards (by omega) (by omega) end_⟩
  termination_by 2 * sizeOf as
  decreasing_by all_goals simp_wf <;> omega
end

/-- The map of arguments passed to the package command supplies one
live word per input field. Its refusal predicate decides validity. -/
theorem Shape.package_accepts (s : Shape) (good : s.valid)
    (input : supplied w a s.width) :
    (s.ranges "entry" [] 0).any (fun r => !(r.accepts a)) = false ↔ s.legal w 0 := by
  rw [accepted_iff (s.ranges_ok (n := s.width) (i := 0) (gs := []) good (by simp [guardBounds]) (by simp)) input,s.ranges_iff good]
  simp [active]

end Vive.Compiler.ValueABI
