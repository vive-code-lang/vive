-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.BitTransfer
import Vive.Core.Optimize.Loops.Lanes.WordProof

namespace Vive.Core.Loops.Lanes.Prefix

open IR (Bin)

private theorem word32 (x : UInt64) (h : x.toNat < UInt32.size) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat.inj
  simp only [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt h]

theorem prefixBinary_projects (op : Bin) (x y : UInt64) (a b : Nat) (hx : x.toNat ≤ a)
    (hy : y.toNat ≤ b) (hs : prefixBinary op a b) :
    (op.eval x.toUInt32.toUInt64 y.toUInt32.toUInt64).toUInt32 = (op.eval x y).toUInt32 := by
  cases op <;> simp [prefixBinary] at hs
  case shl =>
    have h : y.toNat < 32 := Nat.lt_of_le_of_lt hy hs
    have hy0 := word32 y (Nat.lt_trans h (by decide))
    have count : y % 64 < 32 := by
      simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, Nat.mod_eq_of_lt (show y.toNat < 64 by omega), h]
    rw [hy0]
    simp only [IR.Bin.eval,UInt64.toUInt32_shiftLeft _ _ count,UInt32.toUInt32_toUInt64]
  case shr =>
    rw [word32 x (Nat.lt_of_le_of_lt hx hs.1), word32 y (Nat.lt_trans (Nat.lt_of_le_of_lt hy hs.2) (by decide))]
  all_goals simp only [IR.Bin.eval,UInt64.toUInt32_add,UInt64.toUInt32_sub,UInt64.toUInt32_mul,UInt64.toUInt32_and,UInt64.toUInt32_or,UInt64.toUInt32_xor,UInt32.toUInt32_toUInt64]

variable (op : Combine) (read : Nat → UInt64)

private theorem idem (h : op = .least ∨ op = .greatest) (x : UInt64) :
    op.eval x x = x := by
  rcases h with rfl | rfl <;> apply UInt64.toNat_inj.mp
  all_goals simp

private theorem neutral (x : UInt64) : op.eval x op.identity = x :=
  (op.group_fold [] x).symm

/-- Each compare/select contributes one value in source order. -/
def ordered (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | k+1 => op.eval (ordered seed k) (read k)

/-- Evaluate the shuffle positions as emitted. Subtraction on indices
    saturates at lane zero. -/
def round : Nat → Nat → UInt64
  | 0, j => read j
  | r+1, j => op.eval (round r j) (round r (j - 2^r))

private def ending : Nat → Nat → UInt64
  | 0, _ => op.identity
  | k+1, j => op.eval (ending k (j-1)) (read j)

variable (h : op = .least ∨ op = .greatest)

private theorem splitWindow (a b j : Nat) :
    ending op read (a + b) j = op.eval (ending op read a (j-b)) (ending op read b j) := by
  induction b generalizing j with
  | zero => simp [ending, neutral]
  | succ b ih =>
    have sub : j - 1 - b = j - (b + 1) := by omega
    rw [Nat.add_succ, ending, ih, sub, op.assoc, ending]

private theorem round_window (r j : Nat) : round op read r j = ending op read (2^r) j := by
  induction r generalizing j with
  | zero =>
    simp only [round, Nat.pow_zero, ending]
    rw [op.comm, neutral]
  | succ r ih =>
    rw [round, ih, ih, op.comm, ← splitWindow op read, Nat.pow_succ]
    congr 1
    omega

include h in
private theorem boundary (n : Nat) : ending op read (n+1) 0 = read 0 := by
  induction n with
  | zero => simp only [ending]; rw [op.comm, neutral]
  | succ n ih => rw [ending, Nat.zero_sub, ih, idem op h]

include h in
private theorem covers (seed : UInt64) (k j : Nat) (fits : j < k) :
    op.eval seed (ending op read k j) = ordered op read seed (j+1) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [boundary op read h, ordered, ordered]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [ending, Nat.succ_sub_one, ← op.assoc, ih k (by omega)]
      rfl

include h in
/-- Every prefix, including the last value carried to the following group,
    equals the corresponding ordered fold. The suffix consumes the same
    word in either execution. -/
theorem carried (seed : UInt64) (r j : Nat) (fits : j < 2^r) :
    op.eval (round op read r j) seed = ordered op read seed (j+1) := by
  rw [op.comm, round_window op read, covers op read h seed _ _ fits]

/-- Each round composes the contiguous groups ending here and one
    stride earlier. Out-of-range positions receive the identity. -/
def network (pad : α) (compose : α → α → α) (read : Nat → α) : Nat → Nat → α
  | 0, j => read j
  | r+1, j => compose (network pad compose read r j)
      (if j < 2^r then pad else network pad compose read r (j-2^r))

/-- An earlier group acts on the incoming state first. The state at every active
    position is fixed by the source transition, even for noncommuting updates. -/
theorem network_ordered (act : α → β → β) (state : Nat → β) (read : Nat → α)
    (ordered : ∀ i, i < n → act (read i) (state i) = state (i+1))
    (padded : act pad (state 0) = state 0)
    (comp : ∀ a b x, act (compose a b) x = act a (act b x))
    (r j : Nat) (live : j < n) :
    act (network pad compose read r j) (state (j+1-2^r)) = state (j+1) := by
  induction r generalizing j with
  | zero => simpa [network] using ordered j live
  | succ r ih =>
    rw [network, comp, Nat.pow_succ]
    split
    · have h := ih j live
      rw [show j+1-2^r = 0 by omega] at h
      rw [show j+1-2^r*2 = 0 by omega, padded, h]
    · rw [show j+1-2^r*2 = j-2^r+1-2^r by omega, ih _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) live),
          show j-2^r+1 = j+1-2^r by omega, ih j live]

/-- The byte shuffles fill lanes before the first input with the
    identity. This also works for non-idempotent operators such as XOR. -/
abbrev paddedRound := network op.identity op.eval read

theorem padded_carried (seed : UInt64) (r j : Nat) (fits : j < 2^r) :
    op.eval (paddedRound op read r j) seed = ordered op read seed (j+1) := by
  let step := ordered op read seed
  have result := network_ordered op.eval step read
    (fun i _ => op.comm _ _) (op.left_identity seed) op.assoc r j fits
  simpa only [step, show j+1-2^r = 0 by omega, ordered] using result

/-- A zero-filled OR scan on complemented inputs implements AND, with
    a complemented carry and complemented publication mask. -/
theorem complemented_and (seed : UInt64) (n : Nat) :
    ~~~(ordered .band read seed n) = ordered .bor (fun j => ~~~(read j)) (~~~seed) n := by
  have flip (x y : UInt64) : ~~~(x &&& y) = (~~~x) ||| (~~~y) := UInt64.toBitVec_inj.mp BitVec.not_and
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ordered, Combine.eval, Combine.apply, IR.Bin.eval]
    rw [flip, ih]

/-- When comparing the incoming lanes with the carry yields no improvement,
    there is one value for every prefix in the group. -/
theorem unchanged (seed : UInt64) (n : Nat)
    (noImprovement : ∀ i, i < n → op.eval seed (read i) = seed) :
    ordered op read seed n = seed := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordered, ih (fun i hi => noImprovement i (by omega)), noImprovement n (by omega)]

end Vive.Core.Loops.Lanes.Prefix

namespace Vive.Core.Loops.Lanes.Prefix.Narrow
open IR
private def supported (op : Bin) : Bool :=
  op matches .add | .sub | .mul | .band | .bor | .xor

private def widthOK (layout : ByteLayout) : Prop :=
  layout = .u8 ∨ layout = .u16le ∨ layout = .u32le ∨ layout = .u64le

private def low (layout : ByteLayout) (v : UInt64) := v &&& layout.maxValue

private theorem truncation (x mask divisor : UInt64) (bits : Nat)
    (h : mask.toNat = 2^bits - 1) (d : divisor.toNat = 2^bits) :
    x &&& mask = x % divisor := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_mod, h, d, Nat.and_two_pow_sub_one_eq_mod]

private theorem low8 (x : UInt64) : low .u8 x = x.toUInt8.toUInt64 := by
  rw [UInt64.toUInt64_toUInt8]
  exact truncation x 255 256 8 rfl rfl

private theorem low16 (x : UInt64) : low .u16le x = x.toUInt16.toUInt64 := by
  rw [UInt64.toUInt64_toUInt16]
  exact truncation x 65535 65536 16 rfl rfl

private theorem low32 (x : UInt64) : low .u32le x = x.toUInt32.toUInt64 := by
  rw [UInt64.toUInt64_toUInt32]
  exact truncation x 4294967295 4294967296 32 rfl rfl

private theorem low64 (x : UInt64) : low .u64le x = x := by
  change x &&& (~~~0) = x
  simp

theorem lowOp (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (valid : supported op) (a b : UInt64) :
    low layout (op.eval (low layout a) (low layout b)) = low layout (op.eval a b) := by
  rcases w with rfl | rfl | rfl | rfl <;> cases op <;> simp [supported] at valid
  all_goals simp only [IR.Bin.eval, low8, low16, low32, low64,
    UInt64.toUInt8_add, UInt64.toUInt8_sub, UInt64.toUInt8_mul, UInt64.toUInt8_and, UInt64.toUInt8_or, UInt64.toUInt8_xor, UInt8.toUInt8_toUInt64,
    UInt64.toUInt16_add, UInt64.toUInt16_sub, UInt64.toUInt16_mul, UInt64.toUInt16_and, UInt64.toUInt16_or, UInt64.toUInt16_xor, UInt16.toUInt16_toUInt64,
    UInt64.toUInt32_add, UInt64.toUInt32_sub, UInt64.toUInt32_mul, UInt64.toUInt32_and, UInt64.toUInt32_or, UInt64.toUInt32_xor, UInt32.toUInt32_toUInt64]

private def operand (op : Bin) (x : UInt64) :=
  if op matches .sub then -x else x

private def initial (op : Bin) (first : UInt64) : UInt64 :=
  match op with
  | .sub => first + first
  | .mul => 1
  | .band => ~~~0
  | _ => 0

private theorem normalized (op : Bin) (hop : Combine.forScan? op = some c) (a b : UInt64) :
    c.eval a (operand op b) = op.eval a b := by
  cases op <;> simp [Combine.forScan?,Combine.ofBin?] at hop <;> subst c <;>
    simp [operand,Combine.eval,Combine.apply,IR.Bin.eval,UInt64.sub_eq_add_neg]

private theorem isSupported (op : Bin) (hop : Combine.forScan? op = some c) : supported op := by
  cases op <;> simp [Combine.forScan?,Combine.ofBin?] at hop <;> rfl

theorem initialStep (op : Bin) (valid : supported op) (x : UInt64) :
    op.eval (initial op x) x = x := by
  cases op <;> simp [supported] at valid <;>
    simp [initial,IR.Bin.eval,UInt64.add_sub_cancel]

private theorem lowAgain (layout : ByteLayout) (x : UInt64) :
    low layout (low layout x) = low layout x := by simp [low,UInt64.and_assoc]

private theorem lowCombine (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (a b : UInt64) :
    low layout (c.eval (low layout a) (low layout b)) = low layout (c.eval a b) := by
  cases op <;> simp [Combine.forScan?,Combine.ofBin?] at hop <;> subst c
  case add | sub => exact lowOp layout w .add rfl a b
  case mul => exact lowOp layout w .mul rfl a b
  case band => exact lowOp layout w .band rfl a b
  case bor => exact lowOp layout w .bor rfl a b
  case xor => exact lowOp layout w .xor rfl a b

/-- Narrow the carrier after every source update. -/
def orderedLow (layout : ByteLayout) (op : Bin) (read : Nat → UInt64) (seed : UInt64) : Nat → UInt64
  | 0 => low layout seed
  | n+1 => low layout (op.eval (orderedLow layout op read seed n) (read n))

private theorem orderedProjects (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) (seed : UInt64) (n : Nat) :
    low layout (ordered c (fun i => operand op (read i)) seed n) = orderedLow layout op read seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ordered,orderedLow,normalized op hop]
    conv => lhs; rw [← lowOp layout w op (isSupported op hop)]
    conv => rhs; rw [← lowOp layout w op (isSupported op hop)]
    rw [← ih,lowAgain]

/-- At ordinal zero, starting with this seed publishes the original
    first cell. The general carry theorem covers all other starts. -/
theorem firstCell (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) :
    orderedLow layout op read (initial op (read 0)) 1 = low layout (read 0) := by
  rw [← orderedProjects layout w op hop,ordered,ordered,normalized op hop,initialStep op (isSupported op hop)]

/-- The native shuffle and its identity lanes always have the cell's width. -/
abbrev roundLow (layout : ByteLayout) (c : Combine) (read : Nat → UInt64) :=
  network (low layout c.identity) (fun x y => low layout (c.eval x y)) (low layout ∘ read)

private theorem roundProjects (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) (r j : Nat) :
    roundLow layout c read r j = low layout (paddedRound c read r j) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    unfold paddedRound roundLow at ih ⊢
    rw [network, network, ih]
    by_cases h : j < 2^r
    · rw [if_pos h,if_pos h,lowCombine layout w op hop]
    · rw [if_neg h,if_neg h,ih,lowCombine layout w op hop]

/-- The last lane supplies the next tile's incoming state. -/
theorem modularCarry (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (read : Nat → UInt64) (seed : UInt64)
    (r j : Nat) (fits : j < 2^r) :
    low layout (c.eval (roundLow layout c (fun i => operand op (read i)) r j) (low layout seed)) =
      orderedLow layout op read seed (j+1) := by
  rw [roundProjects layout w op hop,lowCombine layout w op hop,padded_carried _ _ _ _ _ fits,
    orderedProjects layout w op hop]

/-- A fixed operand can replace the stream after the first input cell. -/
def fixedInput (op : Bin) (first cell : UInt64) : Nat → UInt64
  | 0 => first
  | _+1 => operand op cell

private theorem fixedProjects (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (first cell : UInt64) (n : Nat) :
    low layout (ordered c (fixedInput op first cell) c.identity (n+1)) =
      orderedLow layout op (fun _ => cell) first n := by
  induction n with
  | zero => simp [ordered,orderedLow,fixedInput,c.left_identity]
  | succ n ih =>
    rw [ordered,orderedLow,fixedInput,normalized op hop]
    conv => lhs; rw [← lowOp layout w op (isSupported op hop)]
    conv => rhs; rw [← lowOp layout w op (isSupported op hop)]
    rw [← ih,lowAgain]

theorem fixedCarry (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (hop : Combine.forScan? op = some c) (first cell : UInt64)
    (r j : Nat) (fits : j < 2^r) :
    low layout (c.eval (roundLow layout c (fixedInput op first cell) r j) (low layout c.identity)) =
      orderedLow layout op (fun _ => cell) first j := by
  rw [roundProjects layout w op hop,lowCombine layout w op hop,padded_carried _ _ _ _ _ fits,
    fixedProjects layout w op hop]

/-- Invert the first update so that the entire tile uses one operand.
    A constant subtraction is addition of its negated operand. -/
theorem fixedSeed (layout : ByteLayout) (w : widthOK layout)
    (op : Bin) (ok : op = .add ∨ op = .xor) (first cell : UInt64) (n : Nat) :
    orderedLow layout op (fun _ => cell) (if op matches .add then first - cell else first ^^^ cell) (n+1) =
      orderedLow layout op (fun _ => cell) first n := by
  induction n with
  | zero =>
    rcases ok with rfl | rfl
    · rw [if_pos rfl,← orderedProjects layout w .add (c:=.add) rfl]
      simp [ordered,orderedLow,Combine.eval,Combine.apply,IR.Bin.eval,operand,UInt64.sub_add_cancel]
    · rw [if_neg (by decide),← orderedProjects layout w .xor (c:=.xor) rfl]
      simp [ordered,orderedLow,Combine.eval,Combine.apply,IR.Bin.eval,operand,UInt64.xor_assoc]
  | succ n ih => rw [orderedLow,ih,orderedLow]

/-- A complete tile with even width needs no carry broadcast for constant XOR. -/
theorem xorCarry (layout : ByteLayout) (w : widthOK layout)
    (cell seed : UInt64) (n : Nat) (even : n % 2 = 0) :
    orderedLow layout .xor (fun _ => cell) seed n = low layout seed := by
  rw [← orderedProjects layout w .xor (c:=.xor) rfl]
  have pairs (k : Nat) : ordered .xor (fun _ => cell) seed (2*k) = seed := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega,ordered,ordered,ih]
      simp [Combine.eval,Combine.apply,IR.Bin.eval,UInt64.xor_assoc]
  change low layout (ordered .xor (fun _ => cell) seed n) = low layout seed
  rw [show n=2*(n/2) by omega,pairs]

end Vive.Core.Loops.Lanes.Prefix.Narrow

namespace Vive.Core.Loops.Lanes.Prefix

private def extremum (largest : Bool) : Combine := if largest then .greatest else .least

/-- The source compares two biased keys and publishes one original cell. -/
def selectBy (largest : Bool) (bias a b : UInt64) : UInt64 :=
  if (a ^^^ bias) < (b ^^^ bias) then (if largest then b else a) else (if largest then a else b)

private theorem encodeChoice (largest : Bool) (bias a b : UInt64) :
    (selectBy largest bias a b) ^^^ bias = (extremum largest).eval (a ^^^ bias) (b ^^^ bias) := by
  cases largest <;> by_cases h : (a ^^^ bias) < (b ^^^ bias) <;>
    simp [selectBy,extremum,h,Combine.eval,Combine.apply]

/-- Fitting the incoming word and bias at entry suffices for all keys. -/
theorem keyFits (mask a b : UInt64) (ha : a &&& mask = a) (hb : b &&& mask = b) :
    (a ^^^ b) &&& mask = a ^^^ b := by
  have distrib : (a ^^^ b) &&& mask = (a &&& mask) ^^^ (b &&& mask) := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_xor, Nat.testBit_and]
    cases mask.toNat.testBit bit <;> simp
  rw [distrib,ha,hb]

def orderedBy (largest : Bool) (bias : UInt64) (read : Nat → UInt64) (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | n+1 => selectBy largest bias (orderedBy largest bias read seed n) (read n)

private theorem keyOrder (largest : Bool) (bias : UInt64) (read : Nat → UInt64) (seed : UInt64) (n : Nat) :
    ordered (extremum largest) (fun i => read i ^^^ bias) (seed ^^^ bias) n =
      orderedBy largest bias read seed n ^^^ bias := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ordered,orderedBy,encodeChoice,ih]

theorem keyedCarry (largest : Bool) (bias : UInt64) (read : Nat → UInt64) (seed : UInt64)
    (r j : Nat) (fits : j < 2^r) :
    (extremum largest).eval (paddedRound (extremum largest) (fun i => read i ^^^ bias) r j)
        (seed ^^^ bias) ^^^ bias = orderedBy largest bias read seed (j+1) := by
  rw [padded_carried _ _ _ _ _ fits,keyOrder]
  simp [UInt64.xor_assoc]
end Vive.Core.Loops.Lanes.Prefix

namespace Vive.Core.Loops.Lanes.Prefix.Predicate

theorem follow_apply (a b : Transfer) (x : UInt64) :
    (a.follow b).apply x = a.apply (b.apply x) := by
  apply UInt64.toNat_inj.mp
  simp only [Transfer.follow, Transfer.apply, UInt64.toNat_xor, UInt64.toNat_and,
    Nat.and_xor_distrib_left, Nat.xor_assoc, Nat.and_assoc]

abbrev Bit (x : UInt64) := x = 0 ∨ x = 1

theorem bit_of_bound (h : x.toNat ≤ 1) : Bit x := by
  simp only [Bit, ← UInt64.toNat_inj, UInt64.reduceToNat]
  omega

private theorem low_bit (layout : ByteLayout) : layout.maxValue &&& 1 = 1 := by cases layout <;> decide

theorem sample_apply (layout : ByteLayout) (hx : Bit x) (h₀ : Bit zero) (h₁ : Bit one) :
    (sample layout zero one).apply x = if x = 0 then zero else one := by
  rcases hx with rfl | rfl
  · simp [Transfer.apply, sample]
  simp only [Transfer.apply, sample, UInt64.and_assoc, low_bit]
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> decide

/-- A raw first cell may have high bits. Evaluate the second update on
    that cell and stop propagation at both positions. -/
def input? (layout : ByteLayout) (first : Option UInt64)
    (eval : Nat → UInt64 → Option UInt64) (i : Nat) : Option Transfer :=
  match first,i with
  | some x,0 => some ⟨x,0⟩
  | some x,1 => (eval 1 x).map fun y => ⟨y,0⟩
  | _,_ => do return sample layout (← eval i 0) (← eval i 1)

def ordered? (first : Option UInt64) (eval : Nat → UInt64 → Option UInt64) (seed : UInt64) : Nat → Option UInt64
  | 0 => some seed
  | i+1 => if i = 0 ∧ first.isSome then first else (ordered? first eval seed i).bind (eval i)

private def state (t : Nat → Transfer) (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | i+1 => (t i).apply (state t seed i)

private theorem regular (layout : ByteLayout) {f : UInt64 → Option UInt64} {t : Transfer}
    (ready : (do return sample layout (← f 0) (← f 1)) = some t)
    (bound : ∀ x, Bit x → ∀ y, f x = some y → Bit y) (bit : Bit x) :
    f x = some (t.apply x) ∧ Bit (t.apply x) := by
  simp only [bind, Option.bind_eq_some, pure, Option.some.injEq] at ready
  obtain ⟨a,h,b,k,rfl⟩ := ready
  have low := bound 0 (.inl rfl) a h
  have high := bound 1 (.inr rfl) b k
  rw [sample_apply layout bit low high]
  rcases bit with rfl | rfl <;> simp [h,k,low,high]

/-- Every live lane and the carry into the next tile follow the scalar
    recurrence. A sample need only succeed on the states the shuffle uses. -/
theorem prefixResult (layout : ByteLayout) (first : Option UInt64)
    (f : Nat → UInt64 → Option UInt64) (seed : UInt64)
    (entry : first.isSome ∨ Bit seed)
    (bound : ∀ i, i < n → ∀ x, Bit x ∨ first = some x → ∀ y, f i x = some y → Bit y)
    (read : Nat → Transfer) (prepared : ∀ i, i < n → input? layout first f i = some (read i))
    (live : j < n) (fits : j < 2^r) :
    let out := (network ⟨0,layout.maxValue⟩ Transfer.follow read r j).apply (seed &&& layout.maxValue)
    ordered? first f seed (j+1) = some out ∧ (j ≠ 0 ∨ first = none → Bit out) := by
  let prev := seed &&& layout.maxValue
  let v := state read prev
  have exactLane (i) (hi : i < n) :
      ordered? first f seed (i+1) = some (v (i+1)) ∧ (i ≠ 0 ∨ first = none → Bit (v (i+1))) := by
    induction i with
    | zero =>
      have h := prepared 0 hi
      cases first with
      | some x =>
        have raw : read 0 = ⟨x,0⟩ := (Option.some.inj h).symm
        simp [ordered?,v,state,raw,Transfer.apply]
      | none =>
        have bit : Bit seed := by simpa using entry
        have full : prev = seed := by rcases bit with a | a <;> simp [prev,a,UInt64.and_comm 1,low_bit]
        obtain ⟨same,small⟩ := regular layout h (fun x hx => bound 0 hi x (.inl hx)) bit
        simpa [ordered?,v,state,full] using And.intro same small
    | succ i ih =>
      obtain ⟨last,bit⟩ := ih (by omega)
      have h := prepared (i+1) hi
      have step : f (i+1) (v (i+1)) = some (v (i+2)) ∧ Bit (v (i+2)) := by
        by_cases exception : i = 0 ∧ first.isSome
        · rcases exception with ⟨rfl,has⟩
          obtain ⟨x,rfl⟩ := Option.isSome_iff_exists.mp has
          obtain ⟨y,got,tr⟩ := Option.map_eq_some.mp h
          have one : v 1 = x := (Option.some.inj last).symm
          have two : v 2 = y := by simp [v,state,←tr,Transfer.apply]
          rw [one,two]
          exact ⟨got,bound 1 hi x (.inr rfl) y got⟩
        · have before : i ≠ 0 ∨ first = none := by cases first <;> simp_all
          apply regular layout _ (fun x hx => bound (i+1) hi x (.inl hx)) (bit before)
          cases first <;> cases i <;> first | exact h | simp at exception
      rw [ordered?,if_neg (by simp),last]
      exact ⟨step.1,fun _ => step.2⟩
  have neutral : (Transfer.mk 0 layout.maxValue).apply (v 0) = v 0 := by
    simp [v,state,prev,Transfer.apply,UInt64.and_comm layout.maxValue,UInt64.and_assoc]
  have lane := network_ordered Transfer.apply v read (fun _ _ => rfl) neutral follow_apply r j live
  rw [show j+1-2^r = 0 by omega] at lane
  simpa only [← lane,v,state,prev] using exactLane j live

end Vive.Core.Loops.Lanes.Prefix.Predicate
