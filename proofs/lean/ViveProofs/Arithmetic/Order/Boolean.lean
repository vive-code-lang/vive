-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Query
import ViveProofs.Arithmetic.Conversion.Input
import Vive.Surface.Bounds

/-! The Boolean result of a strict IEEE comparison. Generic and concrete
constants can give different word expressions on the selected graph. The
same numerical predicate describes both, including negated relations. -/
namespace ViveProofs.Arithmetic.Order.Boolean
open Vive.Core
open Vive.IEEE (Precision Raw)
open Floating (Valid magnitude encoding signWeight unpack)
open Vive.Compiler.Correspondence.Conversion (inputs Schema Tree)
open Vive.Compiler.Correspondence.Conversion.Order
open Conversion.Scaling (natural)
open Conversion (rawInput raw_input)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Surface (Comparison)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {x y : Term}

private def low (p : Precision) (generic : Bool) : Term :=
  if generic then .bin .sub (Terms.sign p) (.lit 1) else .lit ((signWeight p).toUInt64 - 1)

private def inf (p : Precision) (generic : Bool) : Term :=
  if generic then .bin .sub (Terms.sign p) (.bin .shl (.lit 1) (.lit p.fractionBits.toUInt64)) else Terms.infinity p

private def ordered (p : Precision) (generic : Bool) (raw sentinel : Term) : Term :=
  let sign := Terms.sign p
  let mag := Term.bin .band raw (low p generic)
  let rank := Terms.lt raw sign (.bin .add sign mag) (.bin .sub sign mag)
  Terms.lt (inf p generic) mag sentinel rank

private theorem masked (p : Precision) (generic : Bool) (z : Term) :
    natural env (.bin .band z (low p generic)) = natural env (Terms.magnitude p z) := by cases generic <;> rfl

private theorem inf_limit (p : Precision) (generic : Bool) :
    natural env (inf p generic) = p.special*p.unit := by
  cases generic
  · exact inf_eval p
  change ((signWeight p).toUInt64 - (1 <<< (p.fractionBits.toUInt64%64))).toNat = _
  rw [show p.fractionBits.toUInt64%64 = p.fractionBits.toUInt64 by cases p <;> decide]
  exact (key_layout p []).2.2.2.2

private theorem ranked (generic : Bool) (h : Valid p v) (bits : natural env x = encoding p v) (u : Term) :
    natural env (ordered p generic x u) = key p false v (natural env u) := by
  have mag := (masked p generic x).trans (mag_source h bits)
  have sign := sign_eval (env := env) p
  have small := magnitude_lt h
  have span : 2 * signWeight p ≤ 2^64 := by cases p <;> decide
  have pos := Conversion.Scaling.plus sign mag (by omega)
  have neg := Conversion.Scaling.minus sign mag (by omega)
  simp only [ordered, lt_term, inf_limit, mag, nan_test h, key, sign, bits, sign_test h, pos, neg, index]
  cases v.negative <;> simp

/-- The bitwise OR of the magnitudes must be at most infinity if the
    encodings agree, or zero otherwise. -/
def equality (p : Precision) (generic : Bool) (x y : Term) : Test :=
  let limit := Terms.eq x y (inf p generic) (.lit 0)
  .ofCmp .le (.bin .band (.bin .bor x y) (low p generic)) limit

theorem compare_equal (generic : Bool) (h : Valid p v) (t : Valid p w)
    (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    (equality p generic x y).holds env ↔ Equal (atFields p v) (atFields p w) := by
  let u := Term.bin .bor x y
  change natural env (.bin .band u _) ≤ natural env (Terms.eq _ _ _ _) ↔ _
  rw [masked,pattern_eq h t]
  by_cases same : encoding p v = encoding p w
  · have union : natural env u = encoding p v := by
      rw [show natural env u = natural env x ||| natural env y from UInt64.toNat_or ..,a,b,←same,Nat.or_self]
    rw [mag_source h union, ←nan_test h]
    rw [eq_term,a,b,if_pos same,inf_limit]
    omega
  · simp [eq_term,a,b,same,show natural env (.lit 0) = 0 from rfl,u,bor_eq h t a b]

private def test (p : Precision) (generic : Bool) (op : IR.Cmp) (x y : Term) : Test :=
  match op with
  | .eq => equality p generic x y
  | cmp => .ofCmp cmp (ordered p generic x (Terms.mask p)) (ordered p generic y (.lit 0))

def relation (op : IR.Cmp) (x y : Point) : Bool :=
  match op with
  | .eq => decide (Equal x y)
  | .lt => Before x y
  | .le => decide (AtMost x y)

private theorem correct (generic : Bool) (h : Valid p v) (t : Valid p w)
    (a : natural env x = encoding p v) (b : natural env y = encoding p w) (op : IR.Cmp) :
    (test p generic op x y).holds env ↔ relation op (atFields p v) (atFields p w) := by
  have l := ranked generic h a (Terms.mask p)
  have r := ranked generic t b (.lit 0)
  rw [mask_eval] at l
  change _ = key p false w 0 at r
  cases op <;> simp only [relation,decide_eq_true_eq]
  case eq => exact compare_equal generic h t a b
  case lt =>
    rw [←key_lt h t,←l,←r]
    rfl
  case le =>
    rw [←key_le h t,←l,←r]
    rfl

def zeroTest (p : Precision) (generic rightZero : Bool) (op : IR.Cmp) (x : Term) : Test :=
  let sign := Terms.sign p
  let mag := Term.bin .band x (low p generic)
  let flip := Term.bin .xor x sign
  match op with
  | .eq => .ofCmp .le mag (.lit 0)
  | .lt => .ofCmp .lt sign (Terms.lt (inf p generic) mag (.lit 0) (if rightZero then x else flip))
  | .le => .ofCmp .le (Terms.lt (inf p generic) mag (.lit (-1)) (if rightZero then flip else x)) sign

theorem compare_zero (generic rightZero : Bool) (h : Valid p v) (t : Valid p w)
    (bits : natural env x = encoding p v) (zero : magnitude p w = 0) (op : IR.Cmp) :
    (zeroTest p generic rightZero op x).holds env ↔
      if rightZero then relation op (atFields p v) (atFields p w) else relation op (atFields p w) (atFields p v) := by
  have lt (a b : Term) : (Test.ofCmp .lt a b).holds env ↔ natural env a < natural env b := .rfl
  have leq (a b : Term) : (Test.ofCmp .le a b).holds env ↔ natural env a ≤ natural env b := .rfl
  have range : p.special*p.unit < signWeight p ∧ 2*signWeight p ≤ 2^64 := by cases p <;> decide
  have small := magnitude_lt h
  have number : ¬nan p w := by simp [←nan_test t,zero]
  have origin : code p w = 0 := by simp [code,signed,zero]
  cases op <;> cases rightZero <;>
    simp only [relation,zeroTest,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,lt,leq,lt_term,
      masked,mag_source h bits,xor_eval,sign_eval,bits,inf_limit,xor_weight h,
      same t h,same h t,less t h,less h t,le t h,le h t,origin,number,←nan_test h,
      show natural env (.lit 0) = 0 from rfl,show natural env (.lit (-1)) = 2^64-1 from rfl]
  all_goals cases s : v.negative <;> simp [code,signed,whole,s] <;> (try split) <;> omega

def selfTest (p : Precision) (generic : Bool) (op : IR.Cmp) (x : Term) : Test :=
  if op == .lt then .ofCmp .lt x x else .ofCmp .le (.bin .band x (low p generic)) (inf p generic)

/-- A strict inequality with the same operand always fails.
    A non-strict comparison or equality holds exactly for numbers. -/
theorem compare_self (generic : Bool) (h : Valid p v) (bits : natural env x = encoding p v) (op : IR.Cmp) :
    (selfTest p generic op x).holds env ↔
      relation op (atFields p v) (atFields p v) := by
  cases op <;> simp only [relation,decide_eq_true_eq]
  case lt =>
    change natural env x < natural env x ↔ Before _ _
    simp [less h h]
  all_goals
    change natural env (.bin .band x _) ≤ natural env (inf p generic) ↔ _
    simp [masked,mag_source h bits,inf_limit,le h h,same h h,←nan_test h]

private theorem encoding_at (x : Raw p) (read : env i = x.toNat.toUInt64) :
    natural env (rawInput p i) = encoding p (unpack p x) := by
  rw [natural,raw_input p x read,←Floating.encoded_nat (Floating.unpack_valid p x),Floating.encode_unpack]
  exact Floating.word_exact p x

def pairSlots (p : Precision) (x y : Raw p) : Reference.Slots :=
  #[some (.fp p x),some (.fp p y),none]

private def result (p : Precision) (reversed : Bool) (t : Test) : Schema n :=
  let held := if reversed then t.other else t
  ⟨.fp p,.boolean,.accept (.word (Term.choose held (.lit 1) (.lit 0)))⟩

private theorem result_eval (p : Precision) (reversed : Bool) (t : Test) (answer : Bool)
    (correct : t.holds env ↔ answer) :
    (result p reversed t : Schema n).tree.eval env = some (.word (if answer != reversed then 1 else 0)) := by
  cases reversed <;>
    simp [result,Tree.eval,Vive.Compiler.Correspondence.Conversion.Expression.eval,Term.eval_choose,
      Term.eval,Test.holds_other,correct]

def schema (p : Precision) (cmp : Comparison) (generic : Bool) : Schema 2 :=
  let x := rawInput p 0
  let y := rawInput p 1
  result p cmp.reversed (if cmp.swapped then test p generic cmp.op y x else test p generic cmp.op x y)

/-- The second operand of a comparison with one typed input. -/
inductive Operand where
  | self
  | zero (negative : Bool)

def Operand.bits (operand : Operand) (p : Precision) (x : Raw p) : Raw p :=
  match operand with
  | .self => x
  | .zero sign => Vive.IEEE.zero p sign

def unarySchema (p : Precision) (cmp : Comparison) (generic : Bool) (operand : Operand) : Schema 1 :=
  let x := rawInput p 0
  result p cmp.reversed (match operand with
    | .self => selfTest p generic cmp.op x
    | .zero _ => zeroTest p generic (!cmp.swapped) cmp.op x)

def truth (p : Precision) (cmp : Comparison) (left right : Raw p) : Bool :=
  let x := atBits p left
  let y := atBits p right
  let holds := if cmp.swapped then relation cmp.op y x else relation cmp.op x y
  holds != cmp.reversed

theorem computes (p : Precision) (cmp : Comparison) (generic : Bool) (x y : Raw p) :
    (schema p cmp generic).tree.eval (inputs (pairSlots p x y)) =
      some (.word (if truth p cmp x y then 1 else 0)) := by
  let env := inputs (pairSlots p x y)
  have hx := encoding_at (env:=env) (i:=0) x rfl
  have hy := encoding_at (env:=env) (i:=1) y rfl
  unfold schema truth
  apply result_eval
  simp only [at_bits]
  split
  · exact correct generic (Floating.unpack_valid p y) (Floating.unpack_valid p x) hy hx cmp.op
  · exact correct generic (Floating.unpack_valid p x) (Floating.unpack_valid p y) hx hy cmp.op

theorem unary_computes (p : Precision) (cmp : Comparison) (generic : Bool) (operand : Operand) (x : Raw p) :
    (unarySchema p cmp generic operand).tree.eval (inputs (Conversion.unary (.fp p x))) =
      some (.word (if truth p cmp x (operand.bits p x) then 1 else 0)) := by
  let env := inputs (Conversion.unary (.fp p x))
  have hx := encoding_at (env:=env) (i:=0) x rfl
  have h := Floating.unpack_valid p x
  unfold unarySchema truth
  apply result_eval
  cases operand
  · simp only [Operand.bits,at_bits,ite_self]
    exact compare_self generic h hx cmp.op
  · rename_i sign
    have hz : magnitude p (unpack p (Vive.IEEE.zero p sign)) = 0 := by cases p <;> cases sign <;> decide
    have z := compare_zero generic (!cmp.swapped) h (Floating.unpack_valid ..) hx hz cmp.op
    cases swap : cmp.swapped <;> simpa [Operand.bits,at_bits,swap] using z

end ViveProofs.Arithmetic.Order.Boolean
