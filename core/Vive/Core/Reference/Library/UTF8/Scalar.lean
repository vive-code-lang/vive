-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Order

/-! The scalar grammar and its first faulty byte. Lead-specific
    second-byte bounds exclude overlong forms, surrogate values
    and code points beyond the Unicode maximum. -/
namespace Vive.Core.Reference.Library.UTF8

abbrev Octets := Endian.Octets
def next (f : Octets) (a : Nat) : Octets := fun j => f (a+j)
@[simp] theorem next_zero (f : Octets) : next f 0 = f := by funext; simp [next]
@[simp] theorem next_more (f : Octets) (n k) : next (next f n) k = next f (n+k) := by funext; simp [next,Nat.add_assoc]

def ascii (x : Nat) := x<128
def lead (x : Nat) := x<128 ∨ (194≤x ∧ x≤244)
def width (x : Nat) := if x<128 then 1 else if x<224 then 2 else if x<240 then 3 else 4
def low (x : Nat) := if x=224 then 160 else if x=240 then 144 else 128
def high (x : Nat) := if x=237 then 159 else if x=244 then 143 else 191
def continuation (b : Nat) := 128≤b ∧ b≤191
def first (x b : Nat) := low x ≤ b ∧ b ≤ high x
instance (x) : Decidable (ascii x) := inferInstanceAs (Decidable (_ < _))
instance (x) : Decidable (lead x) := inferInstanceAs (Decidable (_ ∨ _))
instance (x) : Decidable (continuation x) := inferInstanceAs (Decidable (_ ∧ _))
instance (x b) : Decidable (first x b) := inferInstanceAs (Decidable (_ ∧ _))
def head (f : Octets) := (f 0).toNat
def size (f : Octets) := width (head f)
def validByte (f : Octets) (i : Nat) := if i = 1 then first (head f) (f i).toNat else continuation (f i).toNat
instance (f : Octets) (i) : Decidable (validByte f i) := by unfold validByte; infer_instance

theorem length (f : Octets) : 1 ≤ size f ∧ size f ≤ 4 := by unfold size width; split <;> first | omega | split <;> first | omega | split <;> omega
theorem bounds (x) : 128 ≤ low x ∧ low x ≤ high x ∧ high x ≤ 191 := by
  unfold low high
  by_cases a : x=224 <;> by_cases b : x=240 <;> by_cases c : x=237 <;> by_cases d : x=244 <;> simp [a,b,c,d] <;> omega
theorem valid_cont (h : validByte f i) : continuation (f i).toNat := by
  have k := bounds (head f)
  unfold validByte at h; split at h
  · unfold first at h; unfold continuation; omega
  · exact h

/-- An admitted leading byte followed by the exact number and ranges
    of continuation bytes required for its Unicode scalar. -/
structure Scalar (f : Octets) (n : Nat) : Prop where
  begins : lead (head f)
  fits : size f ≤ n
  bytes : ∀ i, 0 < i → i < size f → validByte f i

def inspect (f : Octets) (n i : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 => if n ≤ i then some 0 else if validByte f i then inspect f n (i+1) k else some i
def probe (f : Octets) (n : Nat) :=
  if n = 0 then some 0 else if lead (head f) then inspect f n 1 (size f-1) else some 1

variable {f : Octets} {n i k j : Nat}
private theorem inspect_valid (h : i ≤ n) :
    inspect f n i k = none ↔ i+k ≤ n ∧ ∀ j, i ≤ j → j<i+k → validByte f j := by
  induction k generalizing i with
  | zero =>
    constructor
    · intro _; exact ⟨h,by intros; omega⟩
    · intro _; rfl
  | succ k ih =>
    rw [inspect]
    by_cases enough : n ≤ i
    · simp [enough,show ¬i+(k+1) ≤ n by omega]
    rw [if_neg enough]
    by_cases next_ : validByte f i
    · rw [if_pos next_,ih (by omega)]
      constructor
      · rintro ⟨a,p⟩
        refine ⟨by omega,?_⟩
        intro j lo hi
        by_cases e : i=j
        · rwa [←e]
        · exact p j (by omega) (by omega)
      · rintro ⟨a,p⟩; exact ⟨by omega,fun j lo hi => p j (by omega) (by omega)⟩
    · rw [if_neg next_]
      constructor
      · intro h; contradiction
      · rintro ⟨_,p⟩; exact False.elim (next_ (p i (by omega) (by omega)))

theorem probe_valid : probe f n = none ↔ Scalar f n := by
  have u := length f
  unfold probe
  by_cases z : n=0
  · simp only [z,↓reduceIte,reduceCtorEq,false_iff]
    intro h; have := h.fits; omega
  by_cases a : lead (head f)
  · rw [if_neg z,if_pos a,inspect_valid (by omega),show 1+(size f-1)=size f by omega]
    exact ⟨fun p => ⟨a,p.1,p.2⟩,fun s => ⟨s.fits,s.bytes⟩⟩
  · rw [if_neg z,if_neg a]
    exact ⟨by intro e; contradiction,fun h => False.elim (a h.begins)⟩

theorem Scalar.extent (s : Scalar f n) (h : n ≤ k) : Scalar f k := ⟨s.begins,Nat.le_trans s.fits h,s.bytes⟩
theorem single (x : ascii (head f)) (more : 0<n) : Scalar f n ∧ size f=1 := by
  have one : size f=1 := if_pos x
  exact ⟨⟨.inl x,by omega,by intros; omega⟩,one⟩

end Vive.Core.Reference.Library.UTF8
