import Init.Data.BitVec.Lemmas
import Init.Data.List.Range

namespace Vive.Values.LinearByteFold

/-- Apply a matrix over GF(2) from its columns, numbered least-significant bit first. -/
def sumBits (column : Nat → BitVec m) (x : BitVec n) : Nat → BitVec m
  | 0 => 0
  | k+1 => sumBits column x k ^^^ (if x.getLsbD k then column k else 0)

private theorem singleton_bits (x : BitVec n) (used i : Nat) (bound : used ≤ n) :
    (sumBits (BitVec.twoPow n) x used).getLsbD i = (decide (i < used) && x.getLsbD i) := by
  induction used with
  | zero => simp [sumBits]
  | succ k ih =>
    have kn : k < n := by omega
    simp only [sumBits, BitVec.getLsbD_xor, ih (by omega)]
    by_cases same : i = k
    · subst i
      cases h : x.getLsbD k <;> simp [h, BitVec.getLsbD_twoPow, kn]
    · have below : (i < k+1) ↔ i < k := by omega
      cases h : x.getLsbD k <;> simp [h, BitVec.getLsbD_twoPow, Ne.symm same, below]

private theorem reconstruct (x : BitVec n) : sumBits (BitVec.twoPow n) x n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [singleton_bits x n i (Nat.le_refl _)]
  simp [bound]

structure XorMap (n m : Nat) where
  eval : BitVec n → BitVec m
  add : ∀ x y, eval (x ^^^ y) = eval x ^^^ eval y

theorem XorMap.zero (f : XorMap n m) : f.eval 0#n = 0#m := by simpa using f.add 0 0

private theorem map_sum (f : XorMap n m) (x : BitVec n) (k : Nat) :
    f.eval (sumBits (BitVec.twoPow n) x k) =
      sumBits (fun i => f.eval (BitVec.twoPow n i)) x k := by
  induction k with
  | zero => simp [sumBits, f.zero]
  | succ k ih =>
    simp only [sumBits, f.add, ih]
    cases h : x.getLsbD k <;> simp [h,f.zero]

/-- Agreement on all one-bit inputs suffices for every input of these two maps. -/
theorem XorMap.eq_of_columns (f g : XorMap n m)
    (same : ∀ i < n, f.eval (BitVec.twoPow n i) = g.eval (BitVec.twoPow n i)) (x : BitVec n) :
    f.eval x = g.eval x := by
  have equal (k : Nat) (h : k ≤ n) :
      sumBits (fun i => f.eval (BitVec.twoPow n i)) x k =
      sumBits (fun i => g.eval (BitVec.twoPow n i)) x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [sumBits, ih (by omega), same k (by omega)]
  calc
    f.eval x = f.eval (sumBits (BitVec.twoPow n) x n) := by rw [reconstruct]
    _ = _ := map_sum f x n
    _ = _ := equal n (Nat.le_refl n)
    _ = _ := (map_sum g x n).symm
    _ = g.eval x := by rw [reconstruct]

def XorMap.check? (f g : XorMap n m) : Option (PLift (∀ x, f.eval x = g.eval x)) :=
  if h : (List.range n).all (fun i => f.eval (BitVec.twoPow n i) == g.eval (BitVec.twoPow n i)) then
    some ⟨f.eq_of_columns g fun i hi => beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))⟩
  else none

def XorMap.comp (g : XorMap m k) (f : XorMap n m) : XorMap n k :=
  ⟨fun x => g.eval (f.eval x), fun x y => by dsimp; rw [f.add, g.add]⟩

def XorMap.xor (f g : XorMap n m) : XorMap n m :=
  ⟨fun x => f.eval x ^^^ g.eval x, fun x y => by dsimp; rw [f.add,g.add]; ac_rfl⟩

def XorMap.slice (n width shift : Nat) : XorMap n width :=
  ⟨fun x => (x >>> shift).setWidth width, fun x y => by
    simp only [BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]⟩

/-- Carry-less multiplication by a fixed value is the XOR of its shifted copies. -/
def XorMap.columns (column : Nat → BitVec m) : XorMap n m :=
  ⟨fun x => sumBits column x n, fun x y => by
    suffices h : ∀ k, sumBits column (x ^^^ y) k = sumBits column x k ^^^ sumBits column y k from h n
    intro k
    induction k with
    | zero => simp [sumBits]
    | succ k ih =>
      simp only [sumBits, BitVec.getLsbD_xor, ih]
      rw [show (sumBits column x k ^^^ (if x.getLsbD k then column k else 0)) ^^^
               (sumBits column y k ^^^ (if y.getLsbD k then column k else 0)) =
            (sumBits column x k ^^^ sumBits column y k) ^^^
               ((if x.getLsbD k then column k else 0) ^^^ (if y.getLsbD k then column k else 0)) by ac_rfl]
      cases x.getLsbD k <;> cases y.getLsbD k <;> simp⟩

end Vive.Values.LinearByteFold
