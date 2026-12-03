-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Scalar

/-!
# Recursive public value layouts (S-RECORD-006 through S-RECORD-008)

A product concatenates its fields. A variant stores the zero-based
declaration index, the selected product, and enough zero words to reach
the width of the largest alternative. The validity relation interprets
only the selected product. Inactive domains may exclude zero.
-/

namespace Vive.Compiler.ValueABI

mutual
  inductive Shape where
    | empty
    | scalar (d : Domain)
    | product (head tail : Shape)
    | variant (choices : Arms)
    deriving Repr

  inductive Arms where
    | last (payload : Shape)
    | more (payload : Shape) (tail : Arms)
    deriving Repr
end

mutual
  def Shape.width : Shape → Nat
    | .empty => 0
    | .scalar _ => 1
    | .product a b => a.width + b.width
    | .variant choices => 1 + choices.width

  def Arms.width : Arms → Nat
    | .last a => a.width
    | .more a xs => max a.width xs.width
end

def Arms.count : Arms → Nat
  | .last _ => 1
  | .more _ xs => 1 + xs.count

theorem Arms.positive (choices : Arms) : 0 < choices.count := by
  cases choices <;> simp [count]; omega

mutual
  def Shape.valid : Shape → Prop
    | .empty => True
    | .scalar d => representable d
    | .product a b => a.valid ∧ b.valid
    | .variant choices => choices.count ≤ 2^64 ∧ choices.valid

  def Arms.valid : Arms → Prop
    | .last a => a.valid
    | .more a xs => a.valid ∧ xs.valid
end

def padding (w : Words) (base size : Nat) := ∀ j < size, w (base + j) = 0

mutual
  def Shape.legal (w : Words) (i : Nat) : Shape → Prop
    | .empty => True
    | .scalar d => fits d (w i)
    | .product a b => a.legal w i ∧ b.legal w (i + a.width)
    | .variant choices => choices.legal w (i + 1) choices.width (w i).toNat 0

  def Arms.legal (w : Words) (start width tag first : Nat) : Arms → Prop
    | .last a => tag = first ∧ a.legal w start ∧ padding w (start+a.width) (width-a.width)
    | .more a xs =>
      if tag = first then a.legal w start ∧ padding w (start+a.width) (width-a.width)
      else xs.legal w start width tag (first+1)
end

variable {width : Nat}

theorem Arms.inBounds (choices : Arms) (h : choices.legal w start width tag first) :
    first ≤ tag ∧ tag < first + choices.count := by
  cases choices with
  | last item => simp only [count,legal] at *; omega
  | more item tail =>
    simp only [count,legal] at *
    split at h
    · omega
    · have := tail.inBounds h
      omega

def Arms.at? (tag first : Nat) : Arms → Option Shape
  | .last a => if tag = first then some a else none
  | .more a xs => if tag = first then some a else xs.at? tag (first+1)

theorem Arms.selected (choices : Arms) :
    choices.legal w start width tag first ↔ ∃ a,
      choices.at? tag first = some a ∧ a.legal w start ∧ padding w (start+a.width) (width-a.width) := by
  cases choices with
  | last item => by_cases match_ : tag = first <;> simp [legal,at?,match_]
  | more item tail =>
    by_cases match_ : tag = first
    · simp [legal,at?,match_]
    · simpa [legal,at?,match_] using tail.selected (first := first+1)

private theorem Shape.noWords (s : Shape) (size : s.width = 0) : s.legal w start := by
  cases s with
  | empty => trivial
  | scalar _ | variant _ => simp [Shape.width] at size
  | product a b =>
    simp only [Shape.width] at size
    exact ⟨a.noWords (by omega), b.noWords (by omega)⟩

private theorem Arms.noWords (arms : Arms) (size : arms.width = 0)
    (lo : first ≤ tag) (hi : tag < first + arms.count) : arms.legal w start 0 tag first := by
  have pad (a : Shape) : padding w (start+a.width) (0-a.width) := by simp [padding]
  cases arms with
  | last a =>
    simp only [count] at hi
    exact ⟨by omega, a.noWords size, pad a⟩
  | more a tail =>
    simp only [count] at hi
    simp only [Arms.width] at size
    simp only [legal]
    split
    · exact ⟨a.noWords (by omega), pad a⟩
    · exact tail.noWords (by omega) (by omega) (by omega)

def zeros (start : Nat) : Nat → Plan
  | 0 => .skip
  | n+1 => .both (.require ⟨.eq,.word start,.constant 0⟩) (zeros (start+1) n)

private theorem padding_succ :
    padding w start (n+1) ↔ w start = 0 ∧ padding w (start+1) n := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by omega),fun i hi => by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) (by omega)⟩
  · rintro ⟨h,t⟩ (_|j) hj
    · exact h
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t j (by omega)

theorem zeros_iff (n : Nat) : (zeros start n).run w ↔ padding w start n := by
  induction n generalizing start with
  | zero => simp [zeros,Plan.run,padding]
  | succ n ih => simp [zeros,Plan.run,Test.run,Atom.get,Vive.Core.IR.Cmp.eval,ih,padding_succ]

def tagBound (i n : Nat) : Test := ⟨.le,.word i,.constant (n-1).toUInt64⟩
def tagged (i n : Nat) : Test := ⟨.eq,.word i,.constant n.toUInt64⟩

private theorem tagBound_iff (positive : 0 < n) (bound : n ≤ 2^64) :
    (tagBound i n).run w ↔ (w i).toNat < n := by
  simp only [tagBound,Test.run,Atom.get,Vive.Core.IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat']
  omega

private theorem tagged_iff (bound : n < 2^64) :
    (tagged i n).run w ↔ (w i).toNat = n := by
  simp only [tagged,Test.run,Atom.get,Vive.Core.IR.Cmp.eval,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat']
  omega

mutual
  def Shape.plan (i : Nat) : Shape → Plan
    | .empty => .skip
    | .scalar d => ValueABI.scalar i d
    | .product a b => .both (a.plan i) (b.plan (i+a.width))
    | .variant choices =>
      .both (.require (tagBound i choices.count))
        (if choices.width = 0 then .skip else choices.plan i choices.width 0)

  def Arms.plan (i width first : Nat) : Arms → Plan
    | .last a => .both (a.plan (i+1)) (zeros (i+1+a.width) (width-a.width))
    | .more a tail => .select (tagged i first)
        (.both (a.plan (i+1)) (zeros (i+1+a.width) (width-a.width))) (tail.plan i width (first+1))
end

mutual
  /-- The scalar comparisons, tag dispatch and active padding guards
  decide the mathematical validity of every recursive value. -/
  theorem Shape.plan_iff (s : Shape) (good : s.valid) : (s.plan i).run w ↔ s.legal w i := by
    cases s with
    | empty => simp [Shape.plan,Plan.run,Shape.legal]
    | scalar d => exact scalar_iff good
    | product a b =>
      simp only [Shape.plan,Plan.run,Bool.and_eq_true,Shape.legal,a.plan_iff good.1, b.plan_iff good.2]
    | variant choices =>
      simp only [Shape.plan,Plan.run,Bool.and_eq_true,tagBound_iff choices.positive good.1,Shape.legal]
      by_cases limit : (w i).toNat < choices.count
      · simp only [limit,true_and]
        by_cases empty : choices.width = 0
        · simp only [empty, if_true, Plan.run, true_iff]
          exact choices.noWords empty (by omega) (by omega)
        · simp only [empty, if_false]
          exact choices.plan_iff good.2 (by simpa using good.1) (by omega) (by omega)
      · simp only [limit,false_and,false_iff]
        intro h
        have := choices.inBounds h
        omega

  theorem Arms.plan_iff (xs : Arms) {width : Nat} (good : xs.valid) (size : first + xs.count ≤ 2^64)
      (lower : first ≤ (w i).toNat) (upper : (w i).toNat < first+xs.count) :
      (xs.plan i width first).run w ↔ xs.legal w (i+1) width (w i).toNat first := by
    cases xs with
    | last a =>
      simp only [Arms.count] at upper
      have h : (w i).toNat = first := by omega
      simp only [Arms.plan,Plan.run,Bool.and_eq_true,Arms.legal,h,true_and,a.plan_iff good,zeros_iff]
    | more a tail =>
      simp only [Arms.count] at size upper
      have valid := tagged_iff (i := i) (w := w) (show first < 2^64 by omega)
      by_cases h : (w i).toNat = first
      · simp only [Arms.plan,Plan.run,valid,h,if_true,Arms.legal,Bool.and_eq_true,a.plan_iff good.1,zeros_iff]
      · simp only [Arms.plan,Plan.run,valid,h,if_false,Arms.legal]
        exact tail.plan_iff good.2 (by omega) (by omega) (by omega)
end

end Vive.Compiler.ValueABI
