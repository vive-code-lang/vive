-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.NarrowInput

/-!
# NaN payload selection in the raw binary16 narrowing

A source NaN's stored fraction contributes its high ten bits.
A zero extracted payload becomes one, preserving the NaN class.
The high sign bit and all-ones target exponent occupy disjoint
bit fields. The canonical path selects the positive quiet NaN.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields roundBits)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion.Binary16
open Conversion.Scaling (natural times divide plus minus mask mask_of bit join join_rev)

variable {p : Precision} {v : Fields}
variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {s m : Term}
open Vive.Compiler.Correspondence.Conversion (Tree Expression)

theorem drop_fraction (h : Floating.Valid p v) :
    Floating.magnitude p v / 2^(trim p) % 1024 = v.fraction / 2^(trim p) := by
  have bound := (kept_bound h.2).2
  unfold kept at bound
  rw [Floating.magnitude, unit_eq,
    show v.exponent * (2^trim p * 1024) = 2^trim p * (v.exponent * 1024) by ac_rfl,
    Nat.mul_add_div (Nat.two_pow_pos _)]
  simp [Nat.mod_eq_of_lt (show v.fraction / 2^trim p < 1024 by omega)]

theorem payload_eval (h : Floating.Valid p v) (hm : natural env m = Floating.magnitude p v) :
    natural env (Narrow.payload p m) = v.fraction / 2^trim p := by
  rw [Narrow.payload, mask (n := 10) rfl, divide hm (count_eval p) (count_lt p)]
  exact drop_fraction h

theorem inf_eval (hs : natural env s = sign16 v) : natural env (Narrow.inf s) = sign16 v + 31744 :=
  join hs (by rfl) (sign16_aligned v) (by decide)

theorem raw_eval (h : Floating.Valid p v) (hs : natural env s = sign16 v) (hm : natural env m = Floating.magnitude p v) :
    natural env (Narrow.rawNaN p s m) = pattern16 (nanFields p true v) := by
  let f := Narrow.payload p m
  let x := Term.choose (Test.ofCmp .lt f (.lit 1)) (.lit 1) f
  have selected : natural env x = kept p v.fraction := by
    have val : natural env f = v.fraction / 2^trim p := payload_eval h hm
    unfold natural x
    rw [Term.eval_choose]
    change (if natural env f < 1 then (1 : UInt64) else f.eval env).toNat = _
    unfold natural at val
    unfold kept natural
    split
    · change 1 = _
      omega
    · omega
  have aligned := sign16_aligned v
  have image := join (inf_eval hs) selected (n := 10) (by omega) (kept_bound h.2).2
  change natural env (Narrow.rawNaN p s m) = _ at image
  simp only [pattern16, nanFields, ↓reduceIte, Half.encoding]
  exact image

theorem policy_eval (raw : Bool) (h : Floating.Valid p v) (hs : natural env s = sign16 v)
    (hm : natural env m = Floating.magnitude p v) :
    ∃ x, (Narrow.policy p raw s m).eval env = some (.word x) ∧ x.toNat = pattern16 (nanFields p raw v) := by
  cases raw with
  | false =>
    simp only [nanFields, Bool.false_eq_true, ↓reduceIte]
    exact ⟨0x7e00, rfl, rfl⟩
  | true => exact ⟨_, rfl, raw_eval h hs hm⟩

end ViveProofs.Arithmetic.Binary16
