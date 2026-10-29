import Vive.Values.Optimize.LinearByteFold.Algebra
import Vive.Values.Optimize.LinearByteFold.Basis

namespace Vive.Values.LinearByteFold.Product

abbrev Block := BitVec 128

private def octet (x : Block) (i : Nat) : Byte := (x >>> (8*i)).setWidth 8

private theorem step_xor (t : Table) (h : Linear t) (a b : Word) (x y : Byte) :
    step t (a ^^^ b) (x ^^^ y) = step t a x ^^^ step t b y := by
  simp only [step, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]
  rw [show (a.setWidth 8 ^^^ b.setWidth 8 ^^^ (x ^^^ y)) =
    (a.setWidth 8 ^^^ x) ^^^ (b.setWidth 8 ^^^ y) by ac_rfl, h.add]
  ac_rfl

private def readBlock (t : Table) (x : Block) (positions : List Nat) (s : Word) : Word :=
  positions.foldl (fun state i => step t state (octet x i)) s

private theorem read_xor (t : Table) (h : Linear t) (x y : Block) (positions : List Nat) (a b : Word) :
    readBlock t (x ^^^ y) positions (a ^^^ b) = readBlock t x positions a ^^^ readBlock t y positions b := by
  unfold readBlock
  induction positions generalizing a b with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons]
    rw [show octet (x ^^^ y) i = octet x i ^^^ octet y i by
      simp only [octet,BitVec.ushiftRight_xor_distrib,BitVec.setWidth_xor], step_xor t h, ih]

/-- The unoptimized recurrence on exactly sixteen little-endian source bytes. -/
def reference (t : Table) (h : Linear t) : XorMap 128 32 :=
  ⟨fun x => readBlock t x (List.range 16) 0, fun x y => by simpa using read_xor t h x y (List.range 16) 0 0⟩

private def shiftState (t : Table) (h : Linear t) (bytes : Nat) : XorMap 32 32 :=
  ⟨advance t bytes, advance_add t h bytes⟩

private def bytes (x : Block) : List Byte := (List.range 16).map (octet x)

private theorem read_eq (t : Table) (x : Block) (positions : List Nat) (s : Word) :
    readBlock t x positions s = (positions.map (octet x)).foldl (step t) s := by
  unfold readBlock
  induction positions generalizing s with
  | nil => rfl
  | cons i tail ih => simp [ih]

theorem scalar_block (t : Table) (h : Linear t) (x : Block) (s : Word) :
    (bytes x).foldl (step t) s = advance t 16 s ^^^ (reference t h).eval x := by
  have len : (bytes x).length = 16 := by simp [bytes]
  have zero : advance t 16 (0 : Word) = (0 : Word) := (shiftState t h 16).zero
  change _ = _ ^^^ readBlock t x (List.range 16) 0
  rw [read_eq, ← show bytes x = (List.range 16).map (octet x) from rfl,
      fold_eq t h (bytes x) s, fold_eq t h (bytes x) 0, len, zero]
  simp

structure Keys where
  lo : Nat
  hi : Nat

structure Parameters where
  next : Keys
  stripe : Keys
  k4 : Nat
  k5 : Nat
  modulus : Nat
  reciprocal : Nat

/-- Multiply the low bits of a lane by a fixed polynomial without carries. -/
private def multiply (width key : Nat) : XorMap width 128 :=
  XorMap.columns fun i => (BitVec.ofNat 128 key) <<< i

private def piece (bits shift key : Nat) : XorMap 128 128 :=
  (multiply bits key).comp (XorMap.slice 128 bits shift)

def foldMap (k : Keys) : XorMap 128 128 :=
  (piece 64 0 k.lo).xor (piece 64 64 k.hi)

def finishMap (p : Parameters) : XorMap 128 32 :=
  let hi := (XorMap.slice 128 128 64).xor (piece 64 0 p.k4)
  let mid := (XorMap.slice 128 128 32).xor (piece 32 0 p.k5)
  let quotient := piece 32 0 p.reciprocal
  let cancel := (XorMap.slice 128 128 0).xor ((piece 32 0 p.modulus).comp quotient)
  (XorMap.slice 128 32 32).comp (cancel.comp (mid.comp hi))

/-- Long division proposes constants. Only agreement with the checked program
    on every input column can admit them. -/
private def divide (power modulus : Nat) : Nat × Nat := Id.run do
  let mut remainder := 2^power
  let mut quotient := 0
  for i in (List.range (power - 31)).reverse do
    if remainder.testBit (32+i) then
      remainder := remainder ^^^ (modulus <<< i)
      quotient := quotient ||| (1 <<< i)
  return (quotient,remainder)

private def reverse (width x : Nat) : Nat := (BitVec.ofNat width x).reverse.toNat

private def propose (t : Table) : Parameters :=
  let p := (1 <<< 32) ||| reverse 32 (t 128).toNat
  let key := fun n => (reverse 32 (divide n p).2) <<< 1
  ⟨⟨key 160,key 96⟩, ⟨key 544,key 480⟩, key 96,key 64,reverse 33 p,reverse 33 (divide 64 p).1⟩

structure Certificate (t : Table) (h : Linear t) (p : Parameters) : Prop where
  next : ∀ x, (reference t h).eval ((foldMap p.next).eval x) = advance t 16 ((reference t h).eval x)
  stripe : ∀ x, (reference t h).eval ((foldMap p.stripe).eval x) = advance t 64 ((reference t h).eval x)
  finish : ∀ x, (finishMap p).eval x = (reference t h).eval x

def select? (t : Table) (h : Linear t) : Option (Subtype (Certificate t h)) := do
  let p := propose t
  let r := reference t h
  let ⟨last⟩ ← (finishMap p).check? r
  let ⟨next⟩ ← (r.comp (foldMap p.next)).check? ((shiftState t h 16).comp r)
  let ⟨stripe⟩ ← (r.comp (foldMap p.stripe)).check? ((shiftState t h 64).comp r)
  return ⟨p, ⟨next,stripe,last⟩⟩

/-- Each lane may absorb an unrelated next input block at the checked distance. -/
theorem blend (t : Table) (h : Linear t) (k : Keys) (distance : Nat)
    (valid : ∀ x, (reference t h).eval ((foldMap k).eval x) = advance t distance ((reference t h).eval x))
    (x y : Block) : (reference t h).eval ((foldMap k).eval x ^^^ y) =
      advance t distance ((reference t h).eval x) ^^^ (reference t h).eval y := by
  rw [(reference t h).add,valid]

end Vive.Values.LinearByteFold.Product
