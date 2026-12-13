-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model

/-! S-LIBRARY-042 byte comparisons. The first difference, or the
    shorter length for equal prefixes, determines the result. -/
namespace Vive.Core.Reference.Library.Bytes.Order

structure Pair where
  left : ByteView
  right : ByteView
  memory : Memory

namespace Pair

def common (p : Pair) := min p.left.length p.right.length

abbrev a (p : Pair) := byte p.memory p.left
abbrev b (p : Pair) := byte p.memory p.right

def first (p : Pair) : Nat :=
  (List.range p.common).findIdx (fun i => decide (p.a i ≠ p.b i))

/-- Compare the common prefix alone. -/
def prefixOrder (p : Pair) : UInt64 :=
  if p.first = p.common then 1 else if p.a p.first < p.b p.first then 0 else 2

/-- Unsigned lexicographic order, in the library's 0/1/2 encoding. -/
def order (p : Pair) : UInt64 :=
  if p.first < p.common then p.prefixOrder
  else if p.left.length = p.right.length then 1
  else if p.left.length < p.right.length then 0 else 2

def equal (p : Pair) : UInt64 := if p.order = 1 then 1 else 0

theorem bound (p : Pair) : p.first ≤ p.common := by
  simpa [first] using List.findIdx_le_length (xs := List.range p.common) (p := fun i => decide (p.a i ≠ p.b i))

theorem before (p : Pair) (h : j < p.first) : p.a j = p.b j := by
  have e := List.not_of_lt_findIdx (xs := List.range p.common) (p := fun i => decide (p.a i ≠ p.b i)) h
  simpa using e

theorem differs (p : Pair) (h : p.first < p.common) : p.a p.first ≠ p.b p.first := by
  let predicate := fun i => decide (p.a i ≠ p.b i)
  have lt : (List.range p.common).findIdx predicate < (List.range p.common).length := by
    change p.first < (List.range p.common).length
    simpa
  simpa [first,predicate] using List.findIdx_getElem (w := lt)

theorem no_difference (p : Pair) :
    p.first = p.common ↔ ∀ i < p.common, p.a i = p.b i := by
  constructor
  · exact fun eq _ h => p.before (by omega)
  · intro same
    have := p.bound
    by_cases lt : p.first < p.common
    · exact (p.differs lt (same _ lt)).elim
    · omega

theorem prefix_eq (p : Pair) : p.prefixOrder = 1 ↔ p.first = p.common := by
  unfold prefixOrder
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

theorem equal_iff (p : Pair) :
    p.order = 1 ↔ p.left.length = p.right.length ∧ ∀ i < p.common, p.a i = p.b i := by
  rw [←p.no_difference]
  have b := p.bound
  unfold order
  split
  · rename_i h
    rw [prefix_eq]
    omega
  · have eq : p.first = p.common := by omega
    split <;> simp_all
    split <;> decide

theorem less_iff (p : Pair) :
    p.order = 0 ↔ (p.first < p.common ∧ p.a p.first < p.b p.first) ∨
      (p.first = p.common ∧ p.left.length < p.right.length) := by
  have b := p.bound
  by_cases h : p.first < p.common
  · have ne : p.first ≠ p.common := by omega
    simp [order,prefixOrder,h,ne]
  · have eq : p.first = p.common := by omega
    by_cases len : p.left.length = p.right.length <;> simp [order,eq,len]

theorem greater_iff (p : Pair) :
    p.order = 2 ↔ (p.first < p.common ∧ p.b p.first < p.a p.first) ∨
      (p.first = p.common ∧ p.right.length < p.left.length) := by
  have b := p.bound
  by_cases h : p.first < p.common
  · have ne : p.first ≠ p.common := by omega
    have diff := p.differs h
    have d : (p.a p.first).toNat ≠ (p.b p.first).toNat := fun h => diff (UInt8.toNat_inj.mp h)
    simp [order,prefixOrder,h,ne,UInt8.lt_iff_toNat_lt]
    omega
  · have eq : p.first = p.common := by omega
    by_cases len : p.left.length = p.right.length <;> simp [order,eq,len]
    omega

/-- The two descriptors lent to the equal-length prefix worker. -/
def cut (p : Pair) : Pair :=
  ⟨{p.left with length := p.common},{p.right with length := p.common},p.memory⟩

@[simp] theorem cut_common (p : Pair) : p.cut.common = p.common := by simp [cut,common]

@[simp] theorem cut_first (p : Pair) : p.cut.first = p.first := by
  unfold first; rw [cut_common]; rfl

@[simp] theorem cut_order (p : Pair) : p.cut.prefixOrder = p.prefixOrder := by
  unfold prefixOrder; rw [cut_first,cut_common]; rfl

def Sized (p : Pair) := sized p.left ∧ sized p.right

structure Request where
  p : Pair
  sized : p.Sized
  policy : RunPolicy

end Pair

private theorem covers (p w n : Nat) (touch : p ≤ w) :
    ∀ k < n*p+w, ∃ i ≤ n, ∃ j < w, k = i*p+j := by
  induction n with
  | zero =>
    intro k hk
    exact ⟨0, by omega, k, by simpa using hk, by simp⟩
  | succ n ih =>
    intro k hk
    by_cases earlier : k < n*p+w
    · obtain ⟨i,hi,j,hj,h⟩ := ih k earlier
      exact ⟨i,by omega,j,hj,h⟩
    · rw [Nat.succ_mul] at hk
      refine ⟨n+1, by omega, k-(n*p+p), by omega, ?_⟩
      rw [Nat.succ_mul]
      omega

/-- With n+2 touching or overlapping rows, equality to any reference row
    reduces to comparing two windows shifted by one pitch. Offsets start at
    the lowest row. Either end can be the first row in traversal order. -/
theorem equalRows_iff_shifted (b : Nat → UInt8) (p w n r : Nat)
    (touch : p ≤ w) (reference : r < n+2) :
    (∀ i < n+2, ∀ j < w, b (i*p+j) = b (r*p+j)) ↔
    (∀ k < n*p+w, b k = b (k+p)) := by
  constructor
  · intro rows k hk
    obtain ⟨i,hi,j,hj,rfl⟩ := covers p w n touch k hk
    have eq := (rows i (by omega) j hj).trans (rows (i+1) (by omega) j hj).symm
    simpa [Nat.succ_mul, Nat.add_right_comm] using eq
  · intro shifted i hi j hj
    have row : ∀ a < n+2, b (a*p+j) = b j := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        intro h
        have hle := Nat.mul_le_mul_right p (show a ≤ n by omega)
        have eq := shifted (a*p+j) (by omega)
        rw [Nat.succ_mul,Nat.add_right_comm,←eq]
        exact ih (by omega)
    exact (row i hi).trans (row r reference).symm

end Vive.Core.Reference.Library.Bytes.Order
