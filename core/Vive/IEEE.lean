import Vive.IEEE.Sqrt
import Vive.IEEE.Format

/-! Executable scalar IEEE reference. Finite intermediates use unbounded integers.
    A finite input represents significand × 2^scale. -/
namespace Vive.IEEE

def Precision.fractionBits : Precision → Nat | .binary32 => 23 | .binary64 => 52
def Precision.exponentBits : Precision → Nat | .binary32 => 8 | .binary64 => 11
def Precision.width (p : Precision) := 1 + p.exponentBits + p.fractionBits
def Precision.bias (p : Precision) : Int := Int.ofNat (2^(p.exponentBits-1) - 1)
def Precision.unit (p : Precision) : Nat := 2^p.fractionBits
def Precision.special (p : Precision) : Nat := 2^p.exponentBits - 1
abbrev Raw (p : Precision) := BitVec p.width

inductive Number where
  | finite (negative : Bool) (significand : Nat) (scale : Int)
  | infinity (negative : Bool)
  | nan (negative quiet : Bool) (fraction : Nat)
  deriving Repr

private def fields (p : Precision) (negative : Bool) (exponent fraction : Nat) : Raw p :=
  BitVec.ofNat p.width ((if negative then 2^(p.width-1) else 0) + exponent*p.unit + fraction)

def decode (p : Precision) (raw : Raw p) : Number :=
  let n := raw.toNat
  let negative := decide (2^(p.width-1) ≤ n)
  let exponent := (n / p.unit) % (2^p.exponentBits)
  let fraction := n % p.unit
  if exponent == p.special then
    if fraction == 0 then .infinity negative
    else .nan negative (decide (p.unit/2 ≤ fraction)) fraction
  else if exponent == 0 then .finite negative fraction (1 - p.bias - p.fractionBits)
  else .finite negative (p.unit + fraction) (Int.ofNat exponent - p.bias - p.fractionBits)

def zero (p : Precision) (negative : Bool) : Raw p := fields p negative 0 0
def infinity (p : Precision) (negative : Bool) : Raw p := fields p negative p.special 0
def quietNaN (p : Precision) : Raw p := fields p false p.special (p.unit/2)

/-- Exact floor(log2(n/d)) for positive integers. -/
def logRatio (n d : Nat) : Int :=
  let k := Int.ofNat n.log2 - Int.ofNat d.log2
  let reaches := if 0 ≤ k then d * 2^k.toNat ≤ n else d ≤ n * 2^(-k).toNat
  if reaches then k else k-1

/-- Round (n/d) × 2^shift to the nearest integer. A tie chooses an even result. -/
def nearestEven (n d : Nat) (shift : Int) : Nat :=
  let a := n * 2^(max shift 0).toNat
  let b := d * 2^(max (-shift) 0).toNat
  let q := a/b
  let twice := 2*(a%b)
  if b < twice || (b == twice && q%2 == 1) then q+1 else q

/-- Encode a magnitude n/d × 2^scale at the given sign. Rounding is
    nearest, ties to even. A subnormal uses the minimum normal grid. -/
def pack (p : Precision) (negative : Bool) (n d : Nat) (scale : Int) : Raw p :=
  if n == 0 then zero p negative else
  let e := max (1-p.bias) (logRatio n d + scale)
  if p.bias < e then infinity p negative else
  let rounded := nearestEven n d (scale - e + p.fractionBits)
  if rounded < p.unit then fields p negative 0 rounded else
  let carry := 2*p.unit ≤ rounded
  let exponent := if carry then e+1 else e
  let significand := if carry then rounded/2 else rounded
  if p.bias < exponent then infinity p negative
  else fields p negative (exponent+p.bias).toNat (significand-p.unit)

/-- Round a lexed positive decimal directly at the requested precision.
    Outside these decimal orders even the half-subnormal and overflow
    rounding boundaries have already been crossed. -/
def ofDecimal (p : Precision) (spelling : String) : Raw p := Id.run do
  let parts := ((spelling.replace "_" "").toLower).splitOn "e"
  let exponent := (parts[1]?.getD "0").replace "+" ""
  let digits := parts.head!.splitOn "."
  let fraction := digits[1]?.getD ""
  let significant := (digits.head! ++ fraction).dropWhile (· == '0')
  if significant.isEmpty then return zero p false
  let shift := exponent.toInt! - Int.ofNat fraction.length
  let order := shift + Int.ofNat significant.length - 1
  if order < (if p == .binary32 then -46 else -324) then return zero p false
  if order > (if p == .binary32 then 38 else 308) then return infinity p false
  return pack p false (significant.toNat! * 10^shift.toNat) (10^(-shift).toNat) 0

private def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(Int.ofNat n) else Int.ofNat n

private def invalid : Number := .nan false true 0

/-- Exact addition before rounding to a destination precision. -/
def sum : Number → Number → Number
  | .nan .., _ | _, .nan .. => invalid
  | .infinity s, .infinity t => if s == t then .infinity s else invalid
  | .infinity s, _ | _, .infinity s => .infinity s
  | .finite s a e, .finite t b f =>
    let common := min e f
    let z := signed s (a * 2^(e-common).toNat) + signed t (b * 2^(f-common).toNat)
    let negative := if z == 0 then s && t else decide (z < 0)
    .finite negative z.natAbs common

/-- Exact multiplication before rounding to a destination precision. -/
def product : Number → Number → Number
  | .nan .., _ | _, .nan .. => invalid
  | .infinity _, .finite _ 0 _ | .finite _ 0 _, .infinity _ => invalid
  | .infinity s, .infinity t | .infinity s, .finite t .. | .finite s .., .infinity t =>
    .infinity (s != t)
  | .finite s a e, .finite t b f => .finite (s != t) (a*b) (e+f)

/-- Round a finite value or encode its special classification. -/
def finish (p : Precision) : Number → Raw p
  | .nan .. => quietNaN p
  | .infinity s => infinity p s
  | .finite s n e => pack p s n 1 e

def negate (p : Precision) (a : Raw p) : Raw p :=
  a ^^^ BitVec.ofNat p.width (2^(p.width-1))

private theorem add_sign_bit (n x : Nat) :
    BitVec.ofNat (n+1) (2^n + x) = BitVec.ofNat (n+1) x ^^^ BitVec.ofNat (n+1) (2^n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lower | rfl
  · simp [hi, Nat.testBit_two_pow_add_gt lower, Nat.ne_of_gt lower]
  · simp [Nat.testBit_two_pow_add_eq]

private theorem fields_negative (p : Precision) (e m : Nat) :
    fields p true e m = negate p (fields p false e m) := by
  simp only [fields,negate,if_true,Bool.false_eq_true,if_false,Nat.zero_add,Nat.add_assoc]
  cases p
  · exact add_sign_bit 31 _
  · exact add_sign_bit 63 _

/-- Rounding the same magnitude at the other sign toggles the sign bit. -/
theorem pack_negative (p : Precision) (n d : Nat) (k : Int) :
    pack p true n d k = negate p (pack p false n d k) := by
  simp only [pack]
  repeat' split
  all_goals apply fields_negative

def add (p : Precision) (a b : Raw p) := finish p (sum (decode p a) (decode p b))
def sub (p : Precision) (a b : Raw p) := add p a (negate p b)
def mul (p : Precision) (a b : Raw p) := finish p (product (decode p a) (decode p b))

def div (p : Precision) (a b : Raw p) : Raw p :=
  match decode p a, decode p b with
  | .nan .., _ | _, .nan .. | .infinity _, .infinity _ | .finite _ 0 _, .finite _ 0 _ => quietNaN p
  | .infinity s, .finite t .. | .finite s .., .finite t 0 _ => infinity p (s != t)
  | .finite s .., .infinity t => zero p (s != t)
  | .finite s n e, .finite t d f => pack p (s != t) n d (e-f)

/-- There is one rounding after the exact product and exact addition. -/
def fma (p : Precision) (a b c : Raw p) :=
  finish p (sum (product (decode p a) (decode p b)) (decode p c))

/-- Scale the exact square to the output significand's grid before rounding.
    Every positive finite binary32/64 operand has a normal square root. -/
def sqrt (p : Precision) (a : Raw p) : Raw p :=
  match decode p a with
  | .finite sign 0 _ => zero p sign
  | .infinity false => infinity p false
  | .finite false n scale =>
    let exponent := (Int.ofNat n.log2 + scale) / 2
    let unitScale := exponent - p.fractionBits
    let radicand := n <<< (scale - 2 * unitScale).toNat
    pack p false (IntegerSqrt.nearest radicand) 1 unitScale
  | _ => quietNaN p

def convert (src dst : Precision) (a : Raw src) := finish dst (decode src a)
def ofWord (p : Precision) (a : UInt64) := pack p false a.toNat 1 0

/-- Moves and bit interchange use Raw unchanged. Arithmetic admits any quiet
    NaN when the reference result is NaN. All other bit patterns must agree. -/
def agrees (p : Precision) (reference actual : Raw p) : Bool :=
  match decode p reference, decode p actual with
  | .nan .., .nan _ true _ => true
  | .nan .., _ => false
  | _, _ => reference == actual

def Binary.apply (op : Binary) (p : Precision) (a b : Raw p) : Raw p := match op with
  | .add => IEEE.add p a b | .sub => IEEE.sub p a b | .mul => IEEE.mul p a b | .div => IEEE.div p a b

/-! Classification of strictly accumulated binary32 values. -/

def Number.isNaN : Number → Bool
  | .nan .. => true
  | _ => false

def Number.isFinite : Number → Bool
  | .finite .. => true
  | _ => false

/-- A NaN or infinity in the exact IEEE execution. -/
def Nonfinite (p : Precision) (value : Raw p) := (decode p value).isFinite = false

private theorem nan_nonfinite (p : Precision) : Nonfinite p (quietNaN p) := by
  unfold Nonfinite
  cases p <;> decide

private theorem inf_nonfinite (p : Precision) (sign : Bool) : Nonfinite p (infinity p sign) := by
  unfold Nonfinite
  cases p <;> cases sign <;> decide

private theorem finish_nonfinite (h : n.isFinite = false) : Nonfinite p (finish p n) := by
  cases n with
  | finite => contradiction
  | infinity s => exact inf_nonfinite p s
  | nan => exact nan_nonfinite p

private theorem sum_nonfinite (x y : Number) (h : x.isFinite = false ∨ y.isFinite = false) :
    (sum x y).isFinite = false := by
  cases x with
  | finite => cases y <;> simp_all [Number.isFinite,sum,invalid]
  | nan => cases y <;> rfl
  | infinity s =>
    cases y with
    | infinity t => cases s <;> cases t <;> rfl
    | finite | nan => rfl

private theorem product_nonfinite (x y : Number) (h : x.isFinite = false ∨ y.isFinite = false) :
    (product x y).isFinite = false := by
  cases x with
  | finite _ n _ => cases y <;> cases n <;> simp_all [Number.isFinite,product,invalid]
  | nan => cases y <;> rfl
  | infinity s =>
    cases y with
    | finite _ n _ => cases n <;> rfl
    | infinity | nan => rfl

theorem add_nonfinite (h : Nonfinite p a ∨ Nonfinite p b) : Nonfinite p (add p a b) :=
  finish_nonfinite (sum_nonfinite _ _ h)

theorem mul_nonfinite (h : Nonfinite p a ∨ Nonfinite p b) : Nonfinite p (mul p a b) :=
  finish_nonfinite (product_nonfinite _ _ h)

theorem fma_nonfinite (h : Nonfinite p a ∨ Nonfinite p b ∨ Nonfinite p c) :
    Nonfinite p (fma p a b c) := by
  apply finish_nonfinite
  apply sum_nonfinite
  rcases h with left | middle | right
  · exact Or.inl (product_nonfinite _ _ (Or.inl left))
  · exact Or.inl (product_nonfinite _ _ (Or.inr middle))
  · exact Or.inr right

theorem sqrt_nonfinite (h : Nonfinite p a) : Nonfinite p (sqrt p a) := by
  unfold Nonfinite at h
  cases x : decode p a with
  | finite => simp [x,Number.isFinite] at h
  | nan => simpa [sqrt,x] using nan_nonfinite p
  | infinity s => cases s <;> simp [sqrt,x,inf_nonfinite,nan_nonfinite]

theorem div_nonfinite_left (h : Nonfinite p a) : Nonfinite p (div p a b) := by
  unfold Nonfinite at h
  cases x : decode p a with
  | finite => simp [x,Number.isFinite] at h
  | nan => cases y : decode p b <;> simp [div,x,y,nan_nonfinite]
  | infinity s => cases y : decode p b <;> simp [div,x,y,nan_nonfinite,inf_nonfinite]

private theorem logRatio_one {n : Nat} (nonzero : n ≠ 0) : logRatio n 1 = (n.log2 : Int) := by
  have one : (1 : Nat).log2 = 0 := by simp [Nat.log2]
  simp [logRatio, one, Nat.log2_self_le nonzero]

private theorem rounding_bound {n : Nat} {shift : Int}
    (limit : shift + (n.log2 : Int) ≤ 23) : nearestEven n 1 shift ≤ 2^24 := by
  let up := (max shift 0).toNat
  let down := (max (-shift) 0).toNat
  have powers : n.log2 + 1 + up ≤ 24 + down := by
    dsimp [up, down]; omega
  have smaller := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos up)
  rw [← Nat.pow_add] at smaller
  have top := Nat.lt_of_lt_of_le smaller (Nat.pow_le_pow_right (by decide : 0 < 2) powers)
  rw [Nat.pow_add] at top
  have q : (n * 2^up) / (2^down) < 2^24 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos down)).2 top
  unfold nearestEven
  dsimp [up, down] at q
  simp only [Nat.one_mul]
  split <;> omega

private theorem fields_regular (neg : Bool) {e frac : Nat} (he : e < 255) (hf : frac < 8388608) :
    (decode .binary32 (fields .binary32 neg e frac)).isNaN = false := by
  have regular (base : Nat) (hbase : base = 0 ∨ base = 2147483648) :
      ((base + e*8388608 + frac) % 4294967296 / 8388608) % 256 = e := by
    rcases hbase with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega : _ < 4294967296)]
    · have q : (0 + e*8388608 + frac)/8388608 = e := by omega
      rw [q, Nat.mod_eq_of_lt (by omega)]
    · have q : (2147483648 + e*8388608 + frac)/8388608 = 256+e := by omega
      rw [q]; omega
  cases neg <;>
    simp only [fields, decode, Precision.width, Precision.exponentBits, Precision.fractionBits,
      Precision.unit, Precision.special, BitVec.toNat_ofNat, Bool.false_eq_true, ↓reduceIte, Nat.reducePow,
      Nat.reduceAdd, Nat.reduceSub, regular 0 (Or.inl rfl), regular 2147483648 (Or.inr rfl),
      show (e == 255) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rfl

private theorem infinite_regular (neg : Bool) :
    (decode .binary32 (infinity .binary32 neg)).isNaN = false := by
  cases neg <;> rfl

private theorem packed_regular (neg : Bool) (n : Nat) (scale : Int) :
    (decode .binary32 (pack .binary32 neg n 1 scale)).isNaN = false := by
  unfold pack
  split
  · cases neg <;> rfl
  rename_i hn
  have nz : n ≠ 0 := by simpa using hn
  rw [logRatio_one nz]
  let e := max (1-(Precision.binary32.bias)) ((n.log2 : Int) + scale)
  let rounded := nearestEven n 1 (scale - e + Precision.binary32.fractionBits)
  have bias : Precision.binary32.bias = 127 := rfl
  have bits : Precision.binary32.fractionBits = 23 := rfl
  have lo : -126 ≤ e := by dsimp [e]; rw [bias]; omega
  have hi : (n.log2 : Int) + scale ≤ e := Int.le_max_right ..
  have bound : rounded ≤ 16777216 := by
    change nearestEven n 1 (scale - e + 23) ≤ 2^24
    exact rounding_bound (by omega)
  let exponent := if 16777216 ≤ rounded then e+1 else e
  let significand := if 16777216 ≤ rounded then rounded/2 else rounded
  change (decode .binary32 (if 127 < e then infinity .binary32 neg
    else if rounded < 8388608 then fields .binary32 neg 0 rounded
    else if 127 < exponent then infinity .binary32 neg
    else fields .binary32 neg (exponent+127).toNat (significand-8388608))).isNaN = false
  by_cases overflow : 127 < e
  · rw [if_pos overflow]; exact infinite_regular neg
  rw [if_neg overflow]
  by_cases tiny : rounded < 8388608
  · rw [if_pos tiny]; exact fields_regular neg (by decide) tiny
  rw [if_neg tiny]
  by_cases finalOverflow : 127 < exponent
  · rw [if_pos finalOverflow]; exact infinite_regular neg
  rw [if_neg finalOverflow]
  apply fields_regular
  · omega
  · dsimp [significand]; split <;> omega

/-- Strict f32 FMA with two finite multiplicands and a non-NaN running sum
    cannot create a NaN. Overflow may leave a signed infinity in the sum. -/
theorem fma32_nonNaN (a b c : Raw .binary32)
    (left : (decode .binary32 a).isFinite = true) (right : (decode .binary32 b).isFinite = true)
    (acc : (decode .binary32 c).isNaN = false) :
    (decode .binary32 (fma .binary32 a b c)).isNaN = false := by
  unfold fma
  cases da : decode .binary32 a <;> simp [da, Number.isFinite] at left
  cases db : decode .binary32 b <;> simp [db, Number.isFinite] at right
  cases dc : decode .binary32 c
  · simp only [da, db, dc, product, sum, finish]
    apply packed_regular
  · simp only [da, db, dc, product, sum, finish]
    apply infinite_regular
  · simp [dc, Number.isNaN] at acc

/-- On this input class the reference admits exactly one bit pattern, even
    when the correctly rounded scalar operation overflows to infinity. -/
theorem fma32_unique (a b c actual : Raw .binary32)
    (left : (decode .binary32 a).isFinite = true) (right : (decode .binary32 b).isFinite = true)
    (acc : (decode .binary32 c).isNaN = false) (ok : agrees .binary32 (fma .binary32 a b c) actual = true) :
    actual = fma .binary32 a b c := by
  have regular := fma32_nonNaN a b c left right acc
  cases src : decode .binary32 (fma .binary32 a b c) <;> cases dst : decode .binary32 actual <;>
    simp [src, dst, Number.isNaN, agrees] at regular ok <;> exact ok.symm

/-- A checked block may keep a lane in a register over arbitrarily many
    successive groups. Its accumulation order remains the source order. -/
theorem finite_fma_fold32 (pairs : List (Raw .binary32 × Raw .binary32)) (initial : Raw .binary32)
    (inputs : ∀ v ∈ pairs, (decode .binary32 v.1).isFinite = true ∧ (decode .binary32 v.2).isFinite = true)
    (start : (decode .binary32 initial).isNaN = false) :
    (decode .binary32 (pairs.foldl (fun acc xy => fma .binary32 xy.1 xy.2 acc) initial)).isNaN = false := by
  induction pairs generalizing initial with
  | nil => exact start
  | cons pair tail ih =>
    obtain ⟨l,r⟩ := inputs pair (List.mem_cons_self ..)
    exact ih _ (fun v hv => inputs v (List.mem_cons_of_mem _ hv)) (fma32_nonNaN pair.1 pair.2 initial l r start)

end Vive.IEEE
