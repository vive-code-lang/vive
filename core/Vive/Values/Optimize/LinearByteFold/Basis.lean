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

theorem XorMap.ext (f g : XorMap n m) (same : ∀ x, f.eval x = g.eval x) : f = g := by
  cases f
  cases g
  cases funext same
  rfl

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

def XorMap.comp (g : XorMap m k) (f : XorMap n m) : XorMap n k :=
  ⟨fun x => g.eval (f.eval x), fun x y => by dsimp; rw [f.add, g.add]⟩

def XorMap.xor (f g : XorMap n m) : XorMap n m :=
  ⟨fun x => f.eval x ^^^ g.eval x, fun x y => by dsimp; rw [f.add,g.add]; ac_rfl⟩

def XorMap.slice (n width shift : Nat) : XorMap n width :=
  ⟨fun x => (x >>> shift).setWidth width, fun x y => by
    simp only [BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]⟩

/-- Clip with a reusable mask when certifying many columns of one width. -/
def clip (width : Nat) : Nat → BitVec width :=
  let mask := 2^width - 1
  fun x => BitVec.ofNatLT (x &&& mask) (by
    apply Nat.lt_of_le_of_lt (@Nat.and_le_right x mask)
    have positive := Nat.two_pow_pos width
    dsimp [mask]
    omega)

theorem clip_eq (width x : Nat) : clip width x = BitVec.ofNat width x := by
  apply BitVec.eq_of_toNat_eq
  simp [clip]

private theorem clipped_slice (x : BitVec n) (width shift : Nat) :
    clip width (x.toNat >>> shift) = (x >>> shift).setWidth width := by
  apply BitVec.eq_of_toNat_eq
  simp [clip]

private def machineSlice (n width shift : Nat) : XorMap n width :=
  ⟨fun x => clip width (x.toNat >>> shift), fun x y => by
    change clip width ((x ^^^ y).toNat >>> shift) =
      clip width (x.toNat >>> shift) ^^^ clip width (y.toNat >>> shift)
    rw [clipped_slice, clipped_slice x, clipped_slice y, BitVec.ushiftRight_xor_distrib,BitVec.setWidth_xor]⟩

@[csimp] private theorem slice_eq_machine : XorMap.slice = machineSlice := by
  funext n width shift
  exact XorMap.ext _ _ fun x => (clipped_slice x width shift).symm

def basisVector (n i : Nat) (hi : i < n) : BitVec n :=
  BitVec.ofNatLT (1 <<< i) (by simpa [Nat.one_shiftLeft] using Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hi)

theorem basisVector_eq (n i : Nat) (hi : i < n) : basisVector n i hi = BitVec.twoPow n i := by
  apply BitVec.eq_of_toNat_eq
  simp [basisVector,Nat.one_shiftLeft,BitVec.toNat_twoPow_of_lt hi]

theorem XorMap.slice_basis (n width shift i : Nat) (inside : i < n) :
    (XorMap.slice n width shift).eval (BitVec.twoPow n i) =
      if shift ≤ i then BitVec.twoPow width (i-shift) else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases passed : shift ≤ i
  · by_cases same : i = shift+j
    · subst i
      simp [XorMap.slice, passed, BitVec.getLsbD_twoPow, inside, hj]
      omega
    · have different : i-shift ≠ j := by omega
      simp [XorMap.slice, passed, BitVec.getLsbD_twoPow, inside, hj, same, different, Ne.symm different]
  · have different : i ≠ shift+j := by omega
    simp [XorMap.slice, passed, BitVec.getLsbD_twoPow, inside, hj, different]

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

theorem XorMap.columns_basis (column : Nat → BitVec m) (i : Nat) (inside : i < n) :
    (XorMap.columns column : XorMap n m).eval (BitVec.twoPow n i) = column i := by
  have partialSum (k : Nat) : sumBits column (BitVec.twoPow n i) k = if i < k then column i else 0 := by
    induction k with
    | zero => simp [sumBits]
    | succ k ih =>
      by_cases eq : i = k
      · subst i
        simp [sumBits, ih, BitVec.getLsbD_twoPow, inside]
      · have below : (i < k + 1) ↔ i < k := by omega
        simp [sumBits, ih, BitVec.getLsbD_twoPow, inside, eq, below]
  simpa [inside] using partialSum n

end Vive.Values.LinearByteFold
