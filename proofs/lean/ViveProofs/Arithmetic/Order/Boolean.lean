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
    encodings agree, or zero otherwise. A known zero tightens either bound. -/
def equality (p : Precision) (generic zero : Bool) (x y : Term) : Test :=
  let limit := if zero then .lit 0 else Terms.eq x y (inf p generic) (.lit 0)
  .ofCmp .le (.bin .band (.bin .bor x y) (low p generic)) limit

theorem compare_equal (generic zero : Bool) (h : Valid p v) (t : Valid p w)
    (a : natural env x = encoding p v) (b : natural env y = encoding p w)
    (known : zero → magnitude p v = 0 ∨ magnitude p w = 0) :
    (equality p generic zero x y).holds env ↔ Equal (atFields p v) (atFields p w) := by
  let u := Term.bin .bor x y
  change natural env (.bin .band u _) ≤ natural env (if zero then .lit 0 else Terms.eq _ _ _ _) ↔ _
  rw [masked,pattern_eq h t]
  by_cases same : encoding p v = encoding p w
  · have union : natural env u = encoding p v := by
      rw [show natural env u = natural env x ||| natural env y from UInt64.toNat_or ..,a,b,←same,Nat.or_self]
    rw [mag_source h union, ←nan_test h]
    split
    · rename_i hz
      have z := known hz
      have m : magnitude p v = magnitude p w := by rw [←mod_sign h,←mod_sign t,same]
      omega
    · rw [eq_term,a,b,if_pos same,inf_limit]
      omega
  · cases zero <;> simp [eq_term,a,b,same,show natural env (.lit 0) = 0 from rfl,u,bor_eq h t a b]

private def test (p : Precision) (generic : Bool) (op : IR.Cmp) (x y : Term) : Test :=
  match op with
  | .eq => equality p generic false x y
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
  case eq => exact compare_equal generic false h t a b (by simp)
  case lt =>
    rw [←key_lt h t,←l,←r]
    rfl
  case le =>
    rw [←key_le h t,←l,←r]
    rfl

private theorem encoding_at (x : Raw p) (read : env i = x.toNat.toUInt64) :
    natural env (rawInput p i) = encoding p (unpack p x) := by
  rw [natural,raw_input p x read,←Floating.encoded_nat (Floating.unpack_valid p x),Floating.encode_unpack]
  exact Floating.word_exact p x

def pairSlots (p : Precision) (x y : Raw p) : Reference.Slots :=
  #[some (.fp p x),some (.fp p y),none]

def schema (p : Precision) (cmp : Comparison) (generic : Bool) : Schema 2 :=
  let x := rawInput p 0
  let y := rawInput p 1
  let t := if cmp.swapped then test p generic cmp.op y x else test p generic cmp.op x y
  let held := if cmp.reversed then t.other else t
  ⟨.fp p,.boolean,.accept (.word (Term.choose held (.lit 1) (.lit 0)))⟩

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
  have left := correct generic (Floating.unpack_valid p x) (Floating.unpack_valid p y) hx hy cmp.op
  have right := correct generic (Floating.unpack_valid p y) (Floating.unpack_valid p x) hy hx cmp.op
  change (schema p cmp generic).tree.eval env = _
  obtain ⟨op,swapped,reversed⟩ := cmp
  cases swapped <;> cases reversed <;>
    simp [schema,truth,at_bits,Tree.eval,Vive.Compiler.Correspondence.Conversion.Expression.eval,Term.eval_choose,
      Term.eval,Test.holds_other,left,right]

end ViveProofs.Arithmetic.Order.Boolean
