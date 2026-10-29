import Init.Data.BitVec.Lemmas
import Init.Data.List.Range
import Init.Data.UInt.Bitwise

/-! Splitting an XOR-linear byte recurrence into independent table lookups. -/
namespace Vive.Values.LinearByteFold

abbrev Byte := BitVec 8
abbrev Word := BitVec 32
abbrev Table := Byte → Word

private def applyBasis : List (Nat × Word) → Byte → Word
  | [], _ => 0
  | (bit, value) :: rest, x =>
    (if x.getLsbD bit then value else 0) ^^^ applyBasis rest x

private theorem applyBasis_xor (basis : List (Nat × Word)) (x y : Byte) :
    applyBasis basis (x ^^^ y) = applyBasis basis x ^^^ applyBasis basis y := by
  induction basis with
  | nil => simp [applyBasis]
  | cons entry rest ih =>
    rcases entry with ⟨bit, value⟩
    simp only [applyBasis, BitVec.getLsbD_xor, ih]
    rw [show ((if x.getLsbD bit then value else 0) ^^^ applyBasis rest x) ^^^
          ((if y.getLsbD bit then value else 0) ^^^ applyBasis rest y) =
          ((if x.getLsbD bit then value else 0) ^^^ (if y.getLsbD bit then value else 0)) ^^^
          (applyBasis rest x ^^^ applyBasis rest y) by ac_rfl]
    cases x.getLsbD bit <;> cases y.getLsbD bit <;> simp

structure Linear (table : Table) : Prop where
  add : ∀ x y, table (x ^^^ y) = table x ^^^ table y

private theorem Linear.zero (h : Linear t) : t 0#8 = 0#32 := by simpa using h.add 0 0

/-- Eight basis entries predict all 256 words. Checking every prediction proves
    additivity even when the initializer has arbitrary control flow. -/
def certify? (table : Table) : Option (PLift (Linear table)) :=
  let basis := (List.range 8).map fun i => (i, table (BitVec.ofNat 8 (2^i)))
  if valid : (List.range 256).all (fun i =>
      let b := BitVec.ofNat 8 i
      table b == applyBasis basis b) = true then
    have same (b : Byte) : table b = applyBasis basis b := by
      have h := List.all_eq_true.mp valid b.toNat (List.mem_range.mpr b.toFin.isLt)
      simpa using h
    some ⟨⟨fun x y => by rw [same (x ^^^ y), same x, same y, applyBasis_xor]⟩⟩
  else none

def step (t : Table) (s : Word) (b : Byte) : Word :=
  (s >>> 8) ^^^ t ((s.setWidth 8) ^^^ b)

private def wordStep (t : Table) (s : Word) (b : Byte) : Word :=
  let state := UInt32.ofBitVec s
  let key := state.toUInt8 ^^^ UInt8.ofBitVec b
  ((state >>> 8) ^^^ UInt32.ofBitVec (t key.toBitVec)).toBitVec

@[csimp] private theorem step_eq_wordStep : step = wordStep := by
  funext t s b
  rfl

def advance (t : Table) : Nat → Word → Word
  | 0, s => s
  | n + 1, s => advance t n (step t s 0)

private theorem step_add (t : Table) (h : Linear t) (s u : Word) (b : Byte) :
    step t (s ^^^ u) b = step t s b ^^^ step t u 0 := by
  simp only [step, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor, BitVec.xor_zero]
  rw [show (s.setWidth 8 ^^^ u.setWidth 8 ^^^ b) = (s.setWidth 8 ^^^ b) ^^^ u.setWidth 8 by
    ac_rfl, h.add]
  ac_rfl

private theorem step_byte (t : Table) (h : Linear t) (s : Word) (b : Byte) :
    step t s b = step t s 0 ^^^ t b := by
  simp [step, h.add, h.zero, BitVec.xor_assoc]

theorem advance_add (t : Table) (h : Linear t) (n : Nat) (s u : Word) :
    advance t n (s ^^^ u) = advance t n s ^^^ advance t n u := by
  induction n generalizing s u with
  | zero => rfl
  | succ n ih => simp only [advance, step_add t h, ih]

def contributions (t : Table) : List Byte → Word
  | [] => 0
  | b :: tail => advance t tail.length (t b) ^^^ contributions t tail

/-- Each input byte contributes its table entry advanced once for every byte
    to its right. Only the starting state couples successive blocks. -/
theorem fold_eq (t : Table) (h : Linear t) (bytes : List Byte) (s : Word) :
    bytes.foldl (step t) s = advance t bytes.length s ^^^ contributions t bytes := by
  induction bytes generalizing s with
  | nil => simp [advance, contributions]
  | cons b tail ih =>
    simp only [List.foldl_cons, List.length_cons, contributions, advance, ih]
    rw [step_byte t h s b, advance_add t h]
    exact BitVec.xor_assoc ..

private theorem slide (t : Table) (s carry : Word) (b : Byte) :
    step t (s ^^^ carry) b = step t s (carry.setWidth 8 ^^^ b) ^^^ (carry >>> 8) := by
  simp only [step, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor, BitVec.xor_assoc]
  ac_rfl

private theorem shift_twice (s : Word) (a b : Nat) : (s >>> a) >>> b = s >>> (a+b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

/-- XOR the four bytes of the incoming state into the first four input bytes.
    After four shifts the carry vanishes, independent of byte order on the host. -/
theorem inject_state (t : Table) (s : Word) (a b c d : Byte) (tail : List Byte) :
    (a :: b :: c :: d :: tail).foldl (step t) s =
    ((s.setWidth 8 ^^^ a) :: ((s >>> 8).setWidth 8 ^^^ b) ::
     ((s >>> 16).setWidth 8 ^^^ c) :: ((s >>> 24).setWidth 8 ^^^ d) :: tail).foldl (step t) 0 := by
  have h16 : (s >>> 8) >>> 8 = s >>> 16 := shift_twice s 8 8
  have h24 : (s >>> 16) >>> 8 = s >>> 24 := shift_twice s 16 8
  have h32 : (s >>> 24) >>> 8 = 0 := (shift_twice s 24 8).trans (BitVec.ushiftRight_eq_zero (by decide))
  simp only [List.foldl_cons]
  rw [show step t s a = step t 0 (s.setWidth 8 ^^^ a) ^^^ (s >>> 8) by simpa using slide t 0 s a,
      slide, h16, slide, h24, slide, h32]
  simp

/-- A block starting with any 32-bit state produces exactly the XOR of its
    position-dependent byte lookups. The remaining bytes can have any length. -/
theorem block_eq (t : Table) (h : Linear t) (s : Word) (a b c d : Byte) (tail : List Byte) :
    (a :: b :: c :: d :: tail).foldl (step t) s = contributions t
      ((s.setWidth 8 ^^^ a) :: ((s >>> 8).setWidth 8 ^^^ b) ::
       ((s >>> 16).setWidth 8 ^^^ c) :: ((s >>> 24).setWidth 8 ^^^ d) :: tail) := by
  have zero (n : Nat) : advance t n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [advance, step, h.zero] using ih
  rw [inject_state, fold_eq t h, zero]
  simp

end Vive.Values.LinearByteFold
