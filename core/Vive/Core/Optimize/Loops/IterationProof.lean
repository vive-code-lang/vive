-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Iteration

/-! Relate trip counts and fitted spans to every visited iteration. -/
namespace Vive.Core.Loops
open Counting

private theorem crossing_sound {d s : Int} (distance : 0 < d) (hit : crossing? d s = some n) :
    (∀ j < n, (j : Int) * s < d) ∧ d ≤ (n : Int) * s := by
  by_cases positive : 0 < s
  · simp [crossing?,positive] at hit

    subst n
    let a := d.toNat
    let b := s.toNat
    have ha : 0 < a := by dsimp [a]; omega
    have hb : 0 < b := by dsimp [b]; omega
    have da : (a : Int) = d := by dsimp [a]; omega
    have sb : (b : Int) = s := by dsimp [b]; omega
    have floor := Nat.div_mul_le_self (a-1) b
    have remainder := Nat.mod_lt (a-1) hb
    have split := Nat.div_add_mod (a-1) b
    rw [Nat.mul_comm] at split
    constructor
    · intro j hj
      change j < (a-1)/b + 1 at hj
      have small : j ≤ (a-1)/b := by omega
      have fit := Nat.mul_le_mul_right b small
      have lt : j*b < a := by omega
      rw [← da, ← sb, ← Int.natCast_mul]
      exact Int.ofNat_lt.mpr lt
    · have enough : a ≤ ((a-1)/b + 1)*b := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [← da, ← sb, ← Int.natCast_mul]
      exact Int.ofNat_le.mpr enough
  · simp [crossing?,positive] at hit

private theorem firstFalse_sound {r : IR.WordRelation} {f z s : Int} {n : Nat} (stride : s ≠ 0)
    (hit : firstFalse? r f z s = some n) :
    (∀ j < n, active r (f+(j : Int)*s) z) ∧ ¬active r (f+(n : Int)*s) z := by
  by_cases initial : active r f z
  · simp only [firstFalse?, initial, not_true_eq_false, if_false] at hit
    cases r with
    | less =>
      change f < z at initial
      have ⟨inside,finish⟩ := crossing_sound (by omega : 0 < z-f) hit
      constructor
      · intro j h; have := inside j h; change f + j*s < z; omega
      · change ¬f + n*s < z; omega
    | atMost =>
      change f ≤ z at initial
      have ⟨inside,finish⟩ := crossing_sound (by omega : 0 < z-f+1) hit
      constructor
      · intro j h; have := inside j h; change f + j*s ≤ z; omega
      · change ¬f + n*s ≤ z; omega
    | greater =>
      change z < f at initial
      have ⟨inside,finish⟩ := crossing_sound (by omega : 0 < f-z) hit
      simp only [Int.mul_neg] at inside finish
      constructor
      · intro j h; have := inside j h; change z < f + j*s; omega
      · change ¬z < f + n*s; omega
    | atLeast =>
      change z ≤ f at initial
      have ⟨inside,finish⟩ := crossing_sound (by omega : 0 < f-z+1) hit
      simp only [Int.mul_neg] at inside finish
      constructor
      · intro j h; have := inside j h; change z ≤ f + j*s; omega
      · change ¬z ≤ f + n*s; omega
    | equal =>
      change f = z at initial
      have one : n = 1 := Option.some.inj hit |>.symm
      subst n
      constructor
      · intro j h
        have : j = 0 := by omega
        simpa [this,active] using initial
      · simp [active,initial]; omega
    | different =>
      change (if (z-f)%s == 0 && 0 < (z-f)/s then some ((z-f)/s).toNat else none) = some n at hit
      split at hit
      · rename_i fits
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fits
        have atEnd := Int.emod_add_ediv' (z-f) s
        rw [fits.1,Int.zero_add] at atEnd
        have signed : (n : Int) = (z-f)/s := by
          have eq := Option.some.inj hit
          omega
        rw [← signed] at atEnd
        constructor
        · intro j before
          have lt : (j : Int) < n := Int.ofNat_lt.mpr before
          by_cases positive : 0 < s
          · have := Int.mul_lt_mul_of_pos_right lt positive
            change f + j*s ≠ z; omega
          · have := Int.mul_lt_mul_of_neg_right lt (by omega : s < 0)
            change f + j*s ≠ z; omega
        · change ¬(f + n*s ≠ z); omega
      · contradiction
  · simp [firstFalse?,initial] at hit
    subst n
    simp [initial]

/-- The trip computation locates the first failing comparison. A post-test
    includes the body visit preceding that comparison. A separate side exit
    may still terminate a source execution before this point. -/
theorem Trip.count_visits (t : Trip) {start limit count : Nat}
    (hit : t.count? start limit = some count) :
    ∃ k, count = k + (if t.postTest then 1 else 0) ∧
      (∀ j < k, t.testHolds start limit j) ∧ ¬t.testHolds start limit k := by
  simp only [count?,guard,Option.bind_eq_bind] at hit
  split at hit
  · rename_i valid
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at valid
    cases found : firstFalse? t.relation (↑start+t.phase) (↑limit) t.step with
    | none => simp [found] at hit
    | some k =>
      have law := firstFalse_sound valid.1.1.1 found
      cases post : t.postTest <;>
        simp [post,found,pure,Option.bind] at hit ⊢ <;>
        split at hit <;> simp_all [Option.bind]
      all_goals first | exact law | exact ⟨k,by omega,law⟩
  · contradiction

/-- With an unshifted pre-test, the last comparison and the final
    counter observe the same value. -/
private theorem Trip.pretested (t : Trip) (post : t.postTest = false) (phase : t.phase = 0)
    (stride : t.step ≠ 0) {start limit count : Nat} (lo : start < UInt64.size) (hi : limit < UInt64.size)
    (crossed : firstFalse? t.relation start limit t.step = some count)
    (last : inWord (↑start + ↑count * t.step)) : t.count? start limit = some count := by
  have first : inWord ↑start := by simp only [inWord,Bool.and_eq_true,decide_eq_true_eq]; omega
  simp [count?,guard,post,phase,stride,lo,hi,first,crossed,last]

theorem Trip.unit_count (t : Trip) (post : t.postTest = false) (phase : t.phase = 0)
    (step_ : t.step = 1) (test : t.relation = .less) {start limit : Nat}
    (lo : start < UInt64.size) (hi : limit < UInt64.size) :
    t.count? start limit = some (limit-start) := by
  apply t.pretested post phase (by simp [step_]) lo hi
  · simp [test,step_,firstFalse?,active,crossing?]
    split <;> simp <;> omega
  · simp only [inWord,step_,Bool.and_eq_true,decide_eq_true_eq]; omega

theorem Trip.descending_count (t : Trip) (post : t.postTest = false) (phase : t.phase = 0)
    (step_ : t.step = -1) (test : t.relation = .greater) {start limit : Nat}
    (lo : start < UInt64.size) (hi : limit < UInt64.size) :
    t.count? start limit = some (start-limit) := by
  apply t.pretested post phase (by simp [step_]) lo hi
  · simp [test,step_,firstFalse?,active,crossing?]
    split <;> simp <;> omega
  · simp only [inWord,step_,Bool.and_eq_true,decide_eq_true_eq]; omega

theorem Trip.last_in_word (t : Trip) {start limit count k : Nat}
    (hit : t.count? start limit = some count) (last : count = k + (if t.postTest then 1 else 0)) :
    let i := (start : Int) + t.phase + (k:Int) * t.step
    0 ≤ i ∧ i < UInt64.size := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp hit
  obtain ⟨j,_,done⟩ := Option.bind_eq_some.mp more
  obtain ⟨_,fit,end_⟩ := Option.bind_eq_some.mp done
  have endCount : j + (if t.postTest then 1 else 0) = count := Option.some.inj end_
  have same : j = k := by omega
  simp only [guard,Option.pure_def] at fit
  by_cases ok : inWord (↑start + t.phase + ↑j * t.step) = true
  · simpa [inWord,same] using ok
  · simp [ok] at fit

theorem Trip.active_of_word (t : Trip) {start limit j : Nat} (h : t.relation.holds i limit)
    (same : (i : Int) = (start : Int) + t.phase + (j : Int) * t.step) : t.testHolds start limit j := by
  unfold testHolds
  rw [← same]
  cases rel : t.relation <;> simp [active,rel,IR.WordRelation.holds] at * <;> omega

theorem Span.covers (s : Span) {base count extent k : Nat}
    (fitted : s.fits base count extent = true) (lap : k < count) :
    0 ≤ s.index base k ∧ s.index base k + s.width ≤ (extent : Int) := by
  have countPos : count ≠ 0 := by omega
  simp [fits, countPos] at fitted
  obtain ⟨_,lower,upper⟩ := fitted
  have within : (k : Int) ≤ ((count-1 : Nat) : Int) := by omega
  have above : (0 : Int) ≤ (k : Int) := by omega
  by_cases pos : 0 ≤ s.step
  · have low := Int.mul_le_mul_of_nonneg_left above pos
    have high := Int.mul_le_mul_of_nonneg_left within pos
    simp only [index, Int.natCast_zero, Int.mul_zero, Int.add_zero] at *
    omega
  · have neg : s.step ≤ 0 := by omega
    have low := Int.mul_le_mul_of_nonpos_left neg within
    have high := Int.mul_le_mul_of_nonpos_left neg above
    simp only [index, Int.natCast_zero, Int.mul_zero, Int.add_zero] at *
    omega

/-- Advancing a private scratch word and recomputing the source expression
    agree even when the counter or product wraps. -/
theorem Motion.advance_linear (base step scale offset : UInt64) :
    (scale*base+offset) + scale*step = scale*(base+step)+offset := by
  rw [UInt64.mul_add]
  ac_rfl

end Vive.Core.Loops
