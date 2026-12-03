-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison

namespace Vive.Core.Loops

inductive TripKind where
  | exact | upper
  deriving BEq, Repr, Inhabited

/-- The comparison which admits another lap, normalized with the induction
    variable on the left. The limit and counter are read on entry to the region. -/
structure Trip where
  test : Nat
  counter : Nat
  step : Int
  phase : Int
  limit : IR.Arg
  relation : IR.WordRelation
  body : Nat
  exit : Nat
  postTest : Bool
  kind : TripKind
  deriving Inhabited

/-- The exact lap count of a strict, pre-tested unit traversal is the
    saturating difference of these unsigned bounds. Its last update reaches
    the limit, including when the limit is an endpoint of the word range. -/
def Trip.distance? (t : Trip) : Option (IR.Arg × IR.Arg) :=
  if t.postTest || t.phase != 0 then none
  else if t.step == 1 && t.relation == .less then some (t.limit,.reg t.counter)
  else if t.step == -1 && t.relation == .greater then some (.reg t.counter,t.limit)
  else none

namespace Counting

def inWord (x : Int) : Bool := 0 ≤ x && x < (UInt64.size : Int)

def active : IR.WordRelation → Int → Int → Prop
  | .less, x, y => x < y
  | .atMost, x, y => x ≤ y
  | .greater, x, y => y < x
  | .atLeast, x, y => y ≤ x
  | .equal, x, y => x = y
  | .different, x, y => x ≠ y

instance (r : IR.WordRelation) (x y : Int) : Decidable (active r x y) := by
  cases r <;> unfold active <;> infer_instance

def crossing? (distance stride : Int) : Option Nat :=
  if 0 < stride then some ((distance.toNat-1)/stride.toNat + 1) else none

def firstFalse? (relation : IR.WordRelation) (first stop step : Int) : Option Nat :=
  if ¬active relation first stop then some 0 else
    match relation with
    | .less => crossing? (stop-first) step
    | .atMost => crossing? (stop-first+1) step
    | .greater => crossing? (first-stop) (-step)
    | .atLeast => crossing? (first-stop+1) (-step)
    | .equal => some 1
    | .different =>
      let gap := stop-first
      if gap % step == 0 && 0 < gap/step then some (gap/step).toNat else none

end Counting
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

/-- Count in mathematical integers. A guard miss covers a wrapping induction
    or an equality bound which the stride skips. A post-test executes one lap
    before its first comparison. With side exits this count bounds body visits. -/
def Trip.count? (t : Trip) (start limit : Nat) : Option Nat := do
  let first := (start : Int) + t.phase
  guard (t.step != 0 && start < UInt64.size && limit < UInt64.size && inWord first)
  let k ← firstFalse? t.relation first limit t.step
  let count := k + (if t.postTest then 1 else 0)
  guard (inWord (first + k * t.step) && inWord ((start : Int) + count * t.step))
  return count

def Trip.testHolds (t : Trip) (start limit lap : Nat) : Prop :=
  active t.relation ((start : Int) + t.phase + (lap : Int)*t.step) limit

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

private theorem unit_cross (start limit : Nat) :
    firstFalse? .less start limit 1 = some (limit - start) := by
  simp [firstFalse?,active,crossing?]
  split <;> simp <;> omega

theorem Trip.unit_count (t : Trip) (post : t.postTest = false) (phase : t.phase = 0)
    (step_ : t.step = 1) (test : t.relation = .less) {start limit : Nat}
    (lo : start < UInt64.size) (hi : limit < UInt64.size) :
    t.count? start limit = some (limit-start) := by
  have fit : inWord ↑start := by simp only [inWord,Bool.and_eq_true,decide_eq_true_eq]; omega
  have final_ : inWord (↑start + ↑(limit-start)) := by simp only [inWord,Bool.and_eq_true,decide_eq_true_eq]; omega
  apply Option.bind_eq_some.mpr
  refine ⟨(),by simp [guard,step_,lo,hi,phase,fit],?_⟩
  apply Option.bind_eq_some.mpr
  refine ⟨limit-start,by simp [test,phase,step_,unit_cross],?_⟩
  apply Option.bind_eq_some.mpr
  exact ⟨(),by simp [guard,step_,phase,post,final_],by simp [post]⟩

private theorem descending_cross (start limit : Nat) :
    firstFalse? .greater start limit (-1) = some (start - limit) := by
  simp [firstFalse?,active,crossing?]
  split <;> simp <;> omega

theorem Trip.descending_count (t : Trip) (post : t.postTest = false) (phase : t.phase = 0)
    (step_ : t.step = -1) (test : t.relation = .greater) {start limit : Nat}
    (lo : start < UInt64.size) (hi : limit < UInt64.size) :
    t.count? start limit = some (start-limit) := by
  have fit : inWord ↑start := by simp only [inWord,Bool.and_eq_true,decide_eq_true_eq]; omega
  have final_ : inWord (↑start + -↑(start-limit)) := by simp only [inWord,Bool.and_eq_true,decide_eq_true_eq]; omega
  apply Option.bind_eq_some.mpr
  refine ⟨(),by simp [guard,step_,lo,hi,phase,fit],?_⟩
  apply Option.bind_eq_some.mpr
  refine ⟨start-limit,by simp [test,phase,step_,descending_cross],?_⟩
  apply Option.bind_eq_some.mpr
  exact ⟨(),by simp [guard,step_,phase,post,final_],by simp [post]⟩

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

/-- An indexed access at one original site. Its first mathematical index is
    `scale * base + offset`; subsequent laps add `step`. The base operand
    is available at the loop header. Extent stability is a separate obligation. -/
structure Span where
  pc : Nat
  view : Nat
  width : Nat
  base : IR.Arg
  scale : Int
  offset : Int
  step : Int
  deriving Repr, Inhabited

def Span.index (s : Span) (base lap : Nat) : Int :=
  s.scale * base + s.offset + s.step * lap

/-- A zero-trip loop never reads either endpoint. An extent in Core's word
    domain makes the successful check also a proof that the index did not wrap. -/
def Span.fits (s : Span) (base count extent : Nat) : Bool :=
  count == 0 || (extent < UInt64.size &&
    let first := s.index base 0
    let last := s.index base (count-1)
    0 ≤ min first last && max first last + (s.width : Int) ≤ (extent : Int))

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

end Vive.Core.Loops
