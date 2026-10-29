import Vive.Values.Optimize.LinearByteFold.Algebra
import Vive.Values.Optimize.LinearByteFold.Basis
import Init.Data.List.FinRange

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

private def consume (t : Table) : Nat → Nat → Word → Word
  | 0, _, s => s
  | n+1, bits, s => consume t n (bits >>> 8) (step t s bits.toUInt8.toBitVec)

private theorem consume_eq (t : Table) (x : Block) (n start : Nat) (s : Word) :
    consume t n (x.toNat >>> (8*start)) s = readBlock t x (List.range' start n) s := by
  induction n generalizing start s with
  | zero => simp [consume,readBlock]
  | succ n ih =>
    rw [consume, List.range'_succ]
    have b : (x.toNat >>> (8*start)).toUInt8.toBitVec = octet x start := by rfl
    rw [b,← Nat.shiftRight_add,show 8*start+8 = 8*(start+1) by omega,ih]
    rfl

private theorem consume_reference (t : Table) (h : Linear t) (x : Block) :
    consume t 16 x.toNat 0 = (reference t h).eval x := by
  simpa [reference,List.range_eq_range'] using consume_eq t x 16 0 0

private def machineReference (t : Table) (h : Linear t) : XorMap 128 32 :=
  ⟨fun x => consume t 16 x.toNat 0, fun x y => by
    change consume t 16 (x ^^^ y).toNat 0 = consume t 16 x.toNat 0 ^^^ consume t 16 y.toNat 0
    simp only [consume_reference t h]
    exact (reference t h).add x y⟩

@[csimp] private theorem reference_eq_machine : @reference = @machineReference := by
  funext t h
  exact XorMap.ext _ _ fun x => (consume_reference t h x).symm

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
  XorMap.columns fun i => BitVec.ofNat 128 (key <<< i)

private theorem clear_top (x : BitVec n) (nz : x.toNat ≠ 0) (hi : x.toNat.log2 < n) :
    (x ^^^ basisVector n x.toNat.log2 hi).toNat < x.toNat := by
  have pos := Nat.two_pow_pos x.toNat.log2
  have floor := Nat.log2_self_le nz
  have q : x.toNat / 2^x.toNat.log2 = 1 := Nat.div_eq_of_lt_le (by simpa using floor)
    (by simpa [Nat.pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n := x.toNat))
  have lower : x.toNat ^^^ 2^x.toNat.log2 < 2^x.toNat.log2 := by
    apply (Nat.div_eq_zero_iff_lt pos).mp
    rw [Nat.xor_div_two_pow,q,Nat.div_self pos]
    rfl
  simpa [basisVector,Nat.one_shiftLeft] using Nat.lt_of_lt_of_le lower floor

/-- Enumerate just the nonzero columns, starting with the highest set bit. -/
private def sparseProduct (key : Nat) (x : BitVec n) : Nat :=
  if zero : x = 0 then 0 else
    let i := x.toNat.log2
    have nz : x.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    let bit := basisVector n i ((Nat.log2_lt nz).mpr x.isLt)
    sparseProduct key (x ^^^ bit) ^^^ (key <<< i)
termination_by x.toNat
decreasing_by apply clear_top; assumption

private theorem sparseProduct_eq (key : Nat) (x : BitVec n) :
    BitVec.ofNat 128 (sparseProduct key x) = (multiply n key).eval x := by
  by_cases zero : x = 0
  · subst x
    rw [sparseProduct]
    simp [(multiply n key).zero]
  · have nz : x.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
    have bound := (Nat.log2_lt nz).mpr x.isLt
    let bit := basisVector n x.toNat.log2 bound
    have column : (multiply n key).eval bit = BitVec.ofNat 128 (key <<< x.toNat.log2) := by
      rw [show bit = BitVec.twoPow n x.toNat.log2 from basisVector_eq ..]
      exact XorMap.columns_basis _ _ bound
    rw [sparseProduct,dif_neg zero,BitVec.ofNat_xor,sparseProduct_eq key (x ^^^ bit), ← column, ← (multiply n key).add]
    simp [BitVec.xor_assoc]
termination_by x.toNat
decreasing_by apply clear_top; assumption

private def machineMultiply (width key : Nat) : XorMap width 128 :=
  ⟨fun x => clip 128 (sparseProduct key x), fun x y => by
    dsimp
    simp only [clip_eq,sparseProduct_eq]
    exact (multiply width key).add x y⟩

@[csimp] private theorem multiply_eq_machine : multiply = machineMultiply := by
  funext width key
  apply XorMap.ext
  intro x
  exact (sparseProduct_eq key x).symm.trans (clip_eq 128 _).symm

private def piece (bits shift key : Nat) : XorMap 128 128 :=
  (multiply bits key).comp (XorMap.slice 128 bits shift)

def foldMap (k : Keys) : XorMap 128 128 :=
  (piece 64 0 k.lo).xor (piece 64 64 k.hi)

private def laneColumn (k : Keys) (i : Nat) : Block :=
  if i < 64 then clip 128 (k.lo <<< i) else clip 128 (k.hi <<< (i-64))

private theorem multiply_basis (width key i : Nat) (hi : i < width) :
    (multiply width key).eval (BitVec.twoPow width i) = BitVec.ofNat 128 (key <<< i) :=
  XorMap.columns_basis (fun j => BitVec.ofNat 128 (key <<< j)) i hi

private theorem foldMap_basis (k : Keys) (i : Nat) (inside : i < 128) :
    (foldMap k).eval (BitVec.twoPow 128 i) = laneColumn k i := by
  change (multiply 64 k.lo).eval ((XorMap.slice 128 64 0).eval _) ^^^
    (multiply 64 k.hi).eval ((XorMap.slice 128 64 64).eval _) = _
  rw [XorMap.slice_basis _ _ _ _ inside,XorMap.slice_basis _ _ _ _ inside]
  have product_zero (key : Nat) : (multiply 64 key).eval (0 : BitVec 64) = (0 : Block) :=
    (multiply 64 key).zero
  by_cases low : i < 64
  · have upper : ¬64 ≤ i := by omega
    simp only [Nat.zero_le,if_true,Nat.sub_zero,upper,if_false,product_zero,
      BitVec.xor_zero,laneColumn,low,clip_eq]
    exact BitVec.xor_zero.trans (multiply_basis 64 k.lo i low)
  · have upper : 64 ≤ i := by omega
    have zero : BitVec.twoPow 64 i = 0 := BitVec.eq_of_toNat_eq (BitVec.toNat_twoPow_of_le upper)
    simp only [Nat.zero_le,if_true,Nat.sub_zero,upper,zero,product_zero,
      BitVec.zero_xor,laneColumn,low,if_false,clip_eq]
    exact BitVec.zero_xor.trans (multiply_basis 64 k.hi (i-64) (by omega))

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

private def shiftBits (feedback : UInt32) : Nat → UInt32 → UInt32
  | 0, x => x
  | n+1, x => shiftBits feedback n ((x >>> 1) ^^^ (if x &&& 1 == 0 then 0 else feedback))

private def propose (t : Table) : Parameters :=
  let feedback := UInt32.ofBitVec (t 128)
  let x64 := shiftBits feedback 32 feedback
  let x96 := shiftBits feedback 32 x64
  let x160 := shiftBits feedback 64 x96
  let x480 := shiftBits feedback 320 x160
  let x544 := shiftBits feedback 64 x480
  let key := fun (v : UInt32) => v.toNat <<< 1
  let p := (1 <<< 32) ||| reverse 32 feedback.toNat
  ⟨⟨key x160,key x96⟩, ⟨key x544,key x480⟩, key x96,key x64,(key feedback) ||| 1,reverse 33 (divide 64 p).1⟩

structure Certificate (t : Table) (h : Linear t) (p : Parameters) : Prop where
  next : ∀ x, (reference t h).eval ((foldMap p.next).eval x) = advance t 16 ((reference t h).eval x)
  stripe : ∀ x, (reference t h).eval ((foldMap p.stripe).eval x) = advance t 64 ((reference t h).eval x)
  finish : ∀ x, (finishMap p).eval x = (reference t h).eval x

private theorem advance_join (t : Table) (a b : Nat) (s : Word) :
    advance t (a+b) s = advance t b (advance t a s) := by
  induction a generalizing s with
  | zero => simp [advance]
  | succ a ih => simpa only [Nat.succ_add,advance] using ih (step t s 0)

private def columnMatches (t : Table) (r : XorMap 128 32) (p : Parameters) (i : Fin 128) : Bool :=
  let x := basisVector 128 i i.isLt
  let result := r.eval x
  let next := advance t 16 result
  (finishMap p).eval x == result && r.eval (laneColumn p.next i) == next &&
    r.eval (laneColumn p.stripe i) == advance t 48 next

def select? (t : Table) (h : Linear t) : Option (Subtype (Certificate t h)) :=
  let p := propose t
  let r := reference t h
  if valid : (List.finRange 128).all (columnMatches t r p) then
    have result (i : Nat) (hi : i < 128) :
        let x := BitVec.twoPow 128 i
        ((finishMap p).eval x = r.eval x ∧
          r.eval ((foldMap p.next).eval x) = advance t 16 (r.eval x)) ∧
          r.eval ((foldMap p.stripe).eval x) = advance t 64 (r.eval x) := by
      have mem : (⟨i,hi⟩ : Fin 128) ∈ List.finRange 128 := List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩
      have eqs := List.all_eq_true.mp valid ⟨i,hi⟩ mem
      simpa only [columnMatches,basisVector_eq,foldMap_basis _ _ hi,Bool.and_eq_true,beq_iff_eq, ← advance_join] using eqs
    have last := (finishMap p).eq_of_columns r fun i hi => (result i hi).1.1
    have next := (r.comp (foldMap p.next)).eq_of_columns ((shiftState t h 16).comp r)
      fun i hi => (result i hi).1.2
    have stripe := (r.comp (foldMap p.stripe)).eq_of_columns ((shiftState t h 64).comp r)
      fun i hi => (result i hi).2
    some ⟨p, ⟨next,stripe,last⟩⟩
  else none

/-- Each lane may absorb an unrelated next input block at the checked distance. -/
theorem blend (t : Table) (h : Linear t) (k : Keys) (distance : Nat)
    (valid : ∀ x, (reference t h).eval ((foldMap k).eval x) = advance t distance ((reference t h).eval x))
    (x y : Block) : (reference t h).eval ((foldMap k).eval x ^^^ y) =
      advance t distance ((reference t h).eval x) ^^^ (reference t h).eval y := by
  rw [(reference t h).add,valid]

private def lane (k : Keys) (x input : Block) := (foldMap k).eval x ^^^ input

structure Stripe where
  a : Block
  b : Block
  c : Block
  d : Block

def Stripe.merge (s : Stripe) (k : Keys) : Block :=
  lane k (lane k (lane k s.a s.b) s.c) s.d

def Stripe.absorb (s more : Stripe) (k : Keys) : Stripe :=
  ⟨lane k s.a more.a, lane k s.b more.b, lane k s.c more.c, lane k s.d more.d⟩

private theorem advance_comm (t : Table) (a b : Nat) (s : Word) :
    advance t a (advance t b s) = advance t b (advance t a s) := by
  rw [← advance_join, Nat.add_comm, advance_join]

/-- Interleaving four independent lanes produces the sequential byte order
    after any additional stripe. -/
theorem stripe_step (t : Table) (h : Linear t) (cert : Certificate t h p) (s more : Stripe) :
    (reference t h).eval ((s.absorb more p.stripe).merge p.next) =
      advance t 64 ((reference t h).eval (s.merge p.next)) ^^^ (reference t h).eval (more.merge p.next) := by
  simp only [Stripe.absorb, Stripe.merge, lane, blend t h p.next 16 cert.next,
    blend t h p.stripe 64 cert.stripe, advance_add t h, advance_comm t 16 64]
  ac_rfl

private theorem octet_widen (s : Word) (i : Nat) :
    octet (s.setWidth 128) i = (s >>> (8*i)).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  have bound : s.toNat < 2^128 := Nat.lt_of_lt_of_le s.isLt (by decide : 2^32 ≤ 2^128)
  simp [octet,Nat.mod_eq_of_lt bound]

private theorem fold_zeros (t : Table) (n : Nat) (s : Word) :
    (List.replicate n (0 : Byte)).foldl (step t) s = advance t n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,advance]
    exact ih (step t s 0)

theorem inject_block (t : Table) (h : Linear t) (s : Word) (x : Block) :
    (reference t h).eval (x ^^^ s.setWidth 128) = (bytes x).foldl (step t) s := by
  have tail (i : Nat) : octet (s.setWidth 128) (4+i) = 0 := by
    rw [octet_widen,BitVec.ushiftRight_eq_zero (by omega)]
    simp
  have encoded : bytes (s.setWidth 128) = s.setWidth 8 :: (s >>> 8).setWidth 8 ::
      (s >>> 16).setWidth 8 :: (s >>> 24).setWidth 8 :: List.replicate 12 0 := by
    change octet _ 0 :: octet _ 1 :: octet _ 2 :: octet _ 3 ::
        (List.range 12).map (fun i => octet (s.setWidth 128) (4+i)) = _
    simp [tail,octet_widen]
    rfl
  have low : (reference t h).eval (s.setWidth 128) = advance t 16 s := by
    change readBlock t (s.setWidth 128) (List.range 16) 0 = _
    rw [read_eq]
    change (bytes (s.setWidth 128)).foldl (step t) 0 = _
    rw [encoded, ← fold_zeros]
    simpa using (inject_state t s 0 0 0 0 (List.replicate 12 0)).symm
  rw [(reference t h).add,low,scalar_block,BitVec.xor_comm]

end Vive.Values.LinearByteFold.Product
