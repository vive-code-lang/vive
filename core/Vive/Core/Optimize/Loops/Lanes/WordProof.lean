-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Combine

namespace Vive.Core.Loops.Lanes

/-- The low bits kept by a native unsigned lane of maximum value `cap`. -/
def narrow (cap : Nat) (word : UInt64) := (word.toNat % (cap+1)).toUInt64

private theorem narrow_fitted (fits : x.toNat ≤ cap) : narrow cap x = x := by
  simp [narrow, Nat.mod_eq_of_lt (by omega : x.toNat < cap+1)]

/-- With a bounded left operand, an oversized right operand always passes
    an unsigned order test and always fails equality. This is the guarded
    narrow comparison emitted for a wide captured word. -/
theorem narrow_left (cmp : IR.Cmp) (x y : UInt64) (cap : Nat) (fits : x.toNat ≤ cap) :
    cmp.eval x y =
      let inner := cmp.eval (narrow cap x) (narrow cap y)
      match cmp with
      | .eq => decide (y.toNat ≤ cap) && inner
      | .lt | .le => decide (cap < y.toNat) || inner := by
  by_cases room : y.toNat ≤ cap
  · cases cmp <;> simp [narrow_fitted fits, narrow_fitted room, room, Nat.not_lt_of_ge room]
  · have above : cap < y.toNat := by omega
    have lt : x < y := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have le : x ≤ y := UInt64.le_iff_toNat_le.mpr (by omega)
    have different : x ≠ y := by rintro rfl; omega
    cases cmp <;> simp [IR.Cmp.eval, room, above, lt, le, different]

/-- With a bounded right operand every unsigned equality or order test
    fails when the left operand exceeds the lane maximum. -/
theorem narrow_right (cmp : IR.Cmp) (x y : UInt64) (cap : Nat) (fits : y.toNat ≤ cap) :
    cmp.eval x y = (decide (x.toNat ≤ cap) && cmp.eval (narrow cap x) (narrow cap y)) := by
  by_cases room : x.toNat ≤ cap
  · simp [narrow_fitted fits, narrow_fitted room, room]
  · have lt : ¬ x < y := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    have le : ¬ x ≤ y := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have different : x ≠ y := by rintro rfl; omega
    cases cmp <;> simp [IR.Cmp.eval, room, lt, le, different]

@[simp] theorem Combine.least_nat (a b : UInt64) :
    (Combine.least.eval a b).toNat = min a.toNat b.toNat := by
  simp only [Combine.eval,Combine.apply,UInt64.lt_iff_toNat_lt]
  split <;> omega

/-- Discarding low bits and shifting back is a mask at the original width. -/
theorem clearLowBits (x count : UInt64) :
    (x >>> count) <<< count = x &&& ((~~~0) <<< count) := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp [UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,BitVec.getElem_shiftLeft']
  by_cases before : i < count.toNat % 64
  · simp [before]
  have index : count.toNat % 64 + (i - count.toNat % 64) = i := by omega
  simp [before,index,hi]
  intro _
  exact BitVec.getElem_allOnes _ (by omega)

private theorem clippedLowDistance (x y : UInt64) (width threshold : Nat)
    (narrow : width ≤ 64) (input : x.toNat < 2^width) (space : y.toNat + threshold ≤ 2^width) :
    min ((x-y).toNat &&& (2^width-1)) threshold = min (x-y).toNat threshold := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : y.toNat ≤ x.toNat
  · have small : (x-y).toNat < 2^width := by
      rw [UInt64.toNat_sub_of_le x y (UInt64.le_iff_toNat_le.mpr h)]
      exact Nat.lt_of_le_of_lt (Nat.sub_le ..) input
    rw [Nat.mod_eq_of_lt small]
  have fits : 2^width ≤ 2^64 := Nat.pow_le_pow_right (by decide) narrow
  have under : (x-y).toNat = 2^64 - y.toNat + x.toNat := by
    rw [UInt64.toNat_sub, Nat.mod_eq_of_lt]
    omega
  have low : 2^width - y.toNat + x.toNat < 2^width := by omega
  have align : (2^64-2^width) % 2^width = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.pow_dvd_pow 2 narrow) (Nat.dvd_refl _))
  have trim : (x-y).toNat % 2^width = 2^width - y.toNat + x.toNat := by
    have split : (x-y).toNat = (2^64-2^width) + (2^width-y.toNat+x.toNat) := by omega
    rw [split, Nat.add_mod, align, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt low]
  rw [trim, under, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- Clamping the shifted unsigned distance is equivalent to clamping
    its low lane at the scaled threshold before the shift. -/
private theorem cappedDistance (x y : UInt64) (width amount limit : Nat)
    (narrow : width ≤ 64) (input : x.toNat < 2^width)
    (space : y.toNat + (limit <<< amount) ≤ 2^width) :
    min ((x-y).toNat >>> amount) limit =
      min ((x-y).toNat &&& (2^width-1)) (limit <<< amount) >>> amount := by
  rw [clippedLowDistance x y width _ narrow input space]
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  have step := Nat.two_pow_pos amount
  by_cases h : (x-y).toNat < limit * 2^amount
  · rw [Nat.min_eq_left (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul step).mpr h)), Nat.min_eq_left (Nat.le_of_lt h)]
  · have cap := Nat.le_of_not_gt h
    rw [Nat.min_eq_right ((Nat.le_div_iff_mul_le step).mpr cap), Nat.min_eq_right cap, Nat.mul_div_cancel _ step]

/-- The word operations in the lane lowerer retain the original minimum.
    `amount` is the effective shift count, after the Core modulo. -/
theorem cappedDistanceWord (x y stop : UInt64) (width amount : Nat)
    (small : width < 64) (count : amount < 64) (input : x.toNat < 2^width)
    (space : y.toNat + (stop.toNat <<< amount) ≤ 2^width) :
    Combine.least.eval ((x-y) >>> amount.toUInt64) stop =
      (Combine.least.eval ((x-y) &&& (2^width-1).toUInt64) (stop.toNat <<< amount).toUInt64) >>> amount.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have sizes : 2^width < 2^64 := Nat.pow_lt_pow_of_lt (by decide) small
  have countFits : amount < 2^64 := by omega
  have maskFits : 2^width-1 < 2^64 := by omega
  have stopFits : (stop.toNat <<< amount) < 2^64 := by omega
  simpa only [Combine.least_nat, UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.toUInt64, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt countFits, Nat.mod_eq_of_lt count, Nat.mod_eq_of_lt maskFits, Nat.mod_eq_of_lt stopFits]
    using cappedDistance x y width amount stop.toNat (Nat.le_of_lt small) input space

@[simp] theorem Combine.greatest_nat (a b : UInt64) :
    (Combine.greatest.eval a b).toNat = max a.toNat b.toNat := by
  simp only [Combine.eval,Combine.apply,UInt64.lt_iff_toNat_lt]
  split <;> omega

theorem Combine.left_identity (op : Combine) (x : UInt64) :
    op.eval op.identity x = x := by
  cases op
  case least | greatest =>
    apply UInt64.toNat_inj.mp
    simp only [Combine.least_nat,Combine.greatest_nat,Combine.identity,UInt64.toNat_not,UInt64.toNat_zero]
    have size : x.toNat < UInt64.size := x.toNat_lt
    omega
  all_goals simp [Combine.eval,Combine.apply,Combine.identity,IR.Bin.eval]

theorem Combine.comm (op : Combine) (a b : UInt64) : op.eval a b = op.eval b a := by
  cases op
  case least | greatest =>
    apply UInt64.toNat_inj.mp
    simp only [Combine.least_nat,Combine.greatest_nat,Nat.min_comm,Nat.max_comm]
  all_goals
    simp [Combine.eval,Combine.apply,IR.Bin.eval,UInt64.add_comm,UInt64.mul_comm,UInt64.xor_comm,UInt64.or_comm,UInt64.and_comm]

theorem Combine.right_identity (op : Combine) (x : UInt64) :
    op.eval x op.identity = x := by rw [op.comm,op.left_identity]

theorem Combine.assoc (op : Combine) (a b c : UInt64) :
    op.eval (op.eval a b) c = op.eval a (op.eval b c) := by
  cases op
  case least | greatest =>
    apply UInt64.toNat_inj.mp
    simp only [Combine.least_nat,Combine.greatest_nat,Nat.min_assoc,Nat.max_assoc]
  all_goals simp [Combine.eval,Combine.apply,IR.Bin.eval, UInt64.add_assoc, UInt64.mul_assoc, UInt64.xor_assoc,
    UInt64.or_assoc, UInt64.and_assoc]

/-- Grouped accumulators begin at the identity and join the live word only on commit. -/
theorem Combine.group_fold (op : Combine) (words : List UInt64) (initial : UInt64) :
    words.foldl op.eval initial = op.eval initial (words.foldl op.eval op.identity) := by
  letI : Std.Associative op.eval := ⟨op.assoc⟩
  conv => lhs; rw [← op.right_identity initial]
  exact List.foldl_assoc

/-- A width projection may shrink the identity. The first contribution
    gives the full and projected partials the same value. For zero laps
    the group driver skips the commit and keeps the entire live seed. -/
theorem Combine.projected_fold (op : Combine) (project : UInt64 → UInt64)
    (commutes : ∀ a b, project (op.eval a b) = op.eval (project a) (project b))
    (words : List UInt64) (fits : ∀ w ∈ words, project w = w) (initial : UInt64) :
    (if words.isEmpty then initial else
      op.eval initial (words.foldl (fun a b => project (op.eval a b)) (project op.identity))) =
      words.foldl op.eval initial := by
  let step := fun a b => project (op.eval a b)
  have rest (xs : List UInt64) (a : UInt64) (live : project a = a) (ok : ∀ x ∈ xs, project x = x) :
      xs.foldl step a = xs.foldl op.eval a := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      have fixed : project (op.eval a x) = op.eval a x := by
        rw [commutes,live,ok x (by simp)]
      simp only [List.foldl_cons,show step a x = op.eval a x from fixed]
      exact ih _ fixed fun v hv => ok v (by simp [hv])
  cases words with
  | nil => rfl
  | cons x xs =>
    have fixed := fits x (by simp)
    have first : step (project op.identity) x = x := by
      have eq := commutes op.identity x
      rw [op.left_identity, fixed] at eq
      simp [step,←eq, fixed]
    rw [op.group_fold]
    change op.eval initial (xs.foldl step (step (project op.identity) x)) =
      op.eval initial (xs.foldl op.eval (op.eval op.identity x))
    rw [first,op.left_identity,rest xs x fixed (fun v hv => fits v (by simp [hv]))]

/-- In a bitwise group, assignment to a narrower unsigned partial
    projects to its low bits. This also covers a general operand mask. -/
theorem Combine.masked_fold (op : Combine) (bitwise : op.isBitwise) (mask : UInt64)
    (words : List UInt64) (fits : ∀ w ∈ words, w &&& mask = w) (initial : UInt64) :
    (if words.isEmpty then initial else
      op.eval initial (words.foldl (fun a b => op.eval a b &&& mask) (op.identity &&& mask))) =
      words.foldl op.eval initial := by
  apply op.projected_fold (· &&& mask) _ words fits
  intro a b
  cases op <;> try contradiction
  all_goals
    apply UInt64.toBitVec_inj.mp
    ext k hk
    simp only [Combine.eval,Combine.apply,IR.Bin.eval,UInt64.toBitVec_and,UInt64.toBitVec_or,UInt64.toBitVec_xor,
      BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_xor]
    cases mask.toBitVec[k] <;> simp

/-- A partial extremum is either a bounded term or its local identity.
    Clamping the identity to the selected unsigned type commutes with
    both extrema. The caller's initial word stays wide through the join. -/
theorem Combine.extremum_fold (op : Combine) (extreme : op = .least ∨ op = .greatest)
    (cap : UInt64) (words : List UInt64) (fits : ∀ w ∈ words, w ≤ cap) (initial : UInt64) :
    let clip := Combine.least.eval cap
    (if words.isEmpty then initial else
      op.eval initial (words.foldl (fun a b => clip (op.eval a b)) (clip op.identity))) =
      words.foldl op.eval initial := by
  apply op.projected_fold (Combine.least.eval cap)
  · intro a b
    apply UInt64.toNat_inj.mp
    rcases extreme with rfl | rfl <;> simp only [Combine.least_nat,Combine.greatest_nat] <;> omega
  · intro x hx
    apply UInt64.toNat_inj.mp
    rw [Combine.least_nat,Nat.min_eq_right (UInt64.le_iff_toNat_le.mp (fits x hx))]

/-- The word cap of a flag and distinct positions below the shift modulus
    suffice to establish the pairwise premise of disjoint_pack. -/
theorem flag_shifts_disjoint (a b i j : UInt64) (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1)
    (hi : i.toNat < 64) (hj : j.toNat < 64) (ne : i ≠ j) :
    (a <<< i) &&& (b <<< j) = 0 := by
  have cases01 (x : UInt64) (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
    simp only [← UInt64.toNat_inj]
    change x.toNat = 0 ∨ x.toNat = 1
    omega
  rcases cases01 a ha with rfl | rfl <;> rcases cases01 b hb with rfl | rfl <;> try simp
  apply UInt64.toBitVec_inj.mp
  ext k hk
  simp [UInt64.toBitVec_shiftLeft,BitVec.getElem_shiftLeft']
  have : i.toNat ≠ j.toNat := fun h => ne (UInt64.toNat_inj.mp h)
  omega

private theorem Combine.disjoint (op : Combine) (packs : op.packsFlags) (a b : UInt64) (h : a &&& b = 0) :
    op.eval a b = a ||| b := by
  have h' : a.toBitVec &&& b.toBitVec = 0 := congrArg UInt64.toBitVec h
  apply UInt64.toBitVec_inj.mp
  cases op with
  | add => exact BitVec.add_eq_or_of_and_eq_zero _ _ h'
  | bor => rfl
  | mul | band | least | greatest => contradiction
  | xor =>
    change a.toBitVec ^^^ b.toBitVec = a.toBitVec ||| b.toBitVec
    ext i hi
    have dis := congrArg (fun (v : BitVec 64) => v[i]) h'
    simp only [BitVec.getElem_and, BitVec.getElem_xor,BitVec.getElem_or] at *
    cases hx : a.toBitVec[i] <;> cases hy : b.toBitVec[i] <;> simp_all

/-- Pack disjoint contributions even when the incoming word overlaps them. -/
theorem Combine.disjoint_pack (op : Combine) (packs : op.packsFlags) (words : List UInt64) (initial : UInt64)
    (hd : words.Pairwise fun a b => a &&& b = 0) :
    words.foldl op.eval initial = op.eval initial (words.foldl (· ||| ·) 0) := by
  have fold (xs : List UInt64) (hp : xs.Pairwise fun a b => a &&& b = 0) (acc : UInt64)
      (ha : ∀ a ∈ xs, acc &&& a = 0) : xs.foldl op.eval acc = xs.foldl (· ||| ·) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      rcases List.pairwise_cons.mp hp with ⟨hx,ht⟩
      simp only [List.foldl_cons, op.disjoint packs acc x (ha x (by simp))]
      apply ih ht
      intro y hy
      have distrib : (acc ||| x) &&& y = (acc &&& y) ||| (x &&& y) := by
        apply UInt64.toBitVec_inj.mp
        ext i hi
        simp only [UInt64.toBitVec_and,UInt64.toBitVec_or,BitVec.getElem_and,BitVec.getElem_or]
        cases y.toBitVec[i] <;> simp
      rw [distrib, hx y hy, ha y (by simp [hy])]
      rfl
  have zero : op.identity = 0 := by cases op <;> simp_all [Combine.identity,Combine.packsFlags]
  rw [op.group_fold, zero, fold words hd 0 (by simp)]

/-- Once two flag positions are disjoint, later intersections stay empty. -/
theorem disjoint_intersection (initial a b : UInt64) (rest : List UInt64) (distinct : a &&& b = 0) :
    (a :: b :: rest).foldl (· &&& ·) initial = 0 := by
  simp only [List.foldl_cons, UInt64.and_assoc, distinct, UInt64.and_zero]
  induction rest with
  | nil => rfl
  | cons x xs ih => simpa using ih

/-- The number of contributions, rather than the caller's initial accumulator,
    controls the width of an additive batch. -/
theorem sum_bounded (words : List UInt64) (bounded : ∀ v ∈ words, v.toNat ≤ cap) :
    (words.map UInt64.toNat).sum ≤ words.length * cap := by
  induction words with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add (bounded v (by simp))
      (ih fun w member => bounded w (by simp [member]))) (Nat.le_of_eq (Nat.add_comm ..))

private theorem narrow_sum (words : List UInt64) (initial : UInt32) :
    words.foldl (fun x y => x+y.toUInt32) initial = initial+UInt32.ofNat (words.map UInt64.toNat).sum := by
  induction words generalizing initial with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,UInt32.ofNat_add,← UInt32.add_assoc]
    rfl

private theorem wide_sum (words : List UInt64) (initial : UInt64) :
    words.foldl (· + ·) initial = initial+UInt64.ofNat (words.map UInt64.toNat).sum := by
  induction words generalizing initial with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,UInt64.ofNat_add,UInt64.ofNat_toNat,
      UInt64.add_assoc]

/-- Flushing a bounded 32-bit partial into any live 64-bit accumulator is
    exactly the original sequence of wrapping word additions. -/
theorem flush_sum32 (words : List UInt64) (initial : UInt64)
    (bounded : ∀ v ∈ words, v.toNat ≤ cap) (fits : words.length * cap < UInt32.size) :
    initial + (words.foldl (fun (x : UInt32) y => x+y.toUInt32) 0).toUInt64 =
      words.foldl (· + ·) initial := by
  let total := (words.map UInt64.toNat).sum
  have fit32 : total < UInt32.size := Nat.lt_of_le_of_lt (sum_bounded words bounded) fits
  have fit64 : total < UInt64.size := Nat.lt_trans fit32 (by decide)
  rw [narrow_sum,UInt32.zero_add,wide_sum]
  congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt32.toNat_toUInt64,UInt32.toNat_ofNat',UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt fit32).trans (Nat.mod_eq_of_lt fit64).symm

theorem flush_xor32 (words : List UInt64) (initial : UInt64)
    (bounded : ∀ v ∈ words, v.toNat < UInt32.size) :
    initial ^^^ (words.foldl (fun (x : UInt32) y => x ^^^ y.toUInt32) 0).toUInt64 =
      words.foldl (· ^^^ ·) initial := by
  have widen (xs : List UInt64) (start : UInt32) (fits : ∀ v ∈ xs, v.toNat < UInt32.size) :
      (xs.foldl (fun (x : UInt32) y => x ^^^ y.toUInt32) start).toUInt64 =
        xs.foldl (· ^^^ ·) start.toUInt64 := by
    induction xs generalizing start with
    | nil => rfl
    | cons w ws ih =>
      have same : w.toUInt32.toUInt64 = w := by
        apply UInt64.toNat_inj.mp
        simp [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (fits w (by simp))]
      simp only [List.foldl_cons,ih _ (fun v member => fits v (by simp [member])),
        UInt32.toUInt64_xor,same]
  rw [widen _ _ bounded]
  exact (Combine.group_fold .xor words initial).symm

end Vive.Core.Loops.Lanes
