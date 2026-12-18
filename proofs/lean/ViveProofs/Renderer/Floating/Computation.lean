-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Operands
import ViveProofs.Renderer.Floating.Platform

/-!
# Value and branch agreement for a parsed C expression

If the parsed fragment uses the validated operands and operator,
`Inputs.computes` constructs its corresponding source outcome.
On success the evaluated integer has exactly the value to store.
On refusal the condition redirects control to the refusal label.
The proof covers both the deterministic and permitted IEEE profiles
through the platform contract.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.C.Scalar
open Vive.C.Floating
open Vive.IEEE (Precision Raw)
open Arithmetic.Floating (Prediction Instruction fromBits encode_unpack unpack_negate word_exact)
open Native.FloatingC (load rhs branch operator overflow resultType)

variable {get : Lookup}

inductive Performs (host : Platform) (get : Lookup) (formula : Formula)
    (test : Option (Expr × String)) (no : String) (ty : CType) : Option Reference.Value → Prop where
  | refuse (redirected : redirect get test = some (some no)) : Performs host get formula test no ty none
  | assign (pass : redirect get test = some none) (computed : formula.eval host get = some n)
      (same : representation v = some ⟨ty, n.val⟩) : Performs host get formula test no ty (some v)

private theorem imported (p : Precision) (arg : ScalarC.Homes.arg h i = some e)
    (read : Eval get e .u64 (UInt64.toNat w)) :
    Performs host get (.integer e) (branch h no (.fromBits p i)) no (carrier p) (fromBits p w) := by
  have cond : redirect get (branch h no (.fromBits p i)) =
      some (if w.toNat < 2 ^ p.width then none else some no) := by
    cases p with
    | binary32 =>
      simp only [branch, arg, Option.map_some]
      by_cases refuse : ScalarInstr.canTakeFailure (.fromBits .binary32 i)
      · rw [if_pos refuse]
        exact redirect_import read
      rw [if_neg refuse,if_pos (import_fits arg read refuse)]
      rfl
    | binary64 => change some none = some (if w.toNat < 2 ^ 64 then none else some no); rw [if_pos w.toNat_lt]
  unfold fromBits
  split
  · rename_i fits
    rw [if_pos fits] at cond
    refine .assign cond read ?_
    simp only [representation, Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  · rename_i high
    rw [if_neg high] at cond
    exact .refuse cond

private theorem converted_op (fn : Vive.IEEE.Binary) : floatingOp? (operator fn) = some fn := by
  cases fn <;> rfl

private theorem computed (model : Contract host choose) (req : Calculation.request get p c = some call) :
    ∃ v, choose (.rounded p (meaning p call)) v ∧ Performs host get (.bits p c) none no (carrier p) v := by
  refine ⟨_, model.rounded p call, .assign (n := ⟨carrier p, (host p call).toNat⟩) rfl ?_ rfl⟩
  rw [Formula.eval, req]
  rfl

theorem Inputs.computes (model : Contract host choose) (inputs : Inputs h get op pred)
    (type_ : resultType op = some ty) (parsed : rhs h domain op = some form) :
    ∃ v, choose pred v ∧ Performs host get form (branch h no op) no ty v := by
  cases inputs <;> cases type_
  case fromBits i w p a =>
    obtain ⟨e, hit, read⟩ := a
    simp [rhs, hit] at parsed
    subst form
    exact ⟨_, model.fixed _, imported p hit read⟩
  case bits p i x a =>
    obtain ⟨e, hit, read⟩ := a
    simp [rhs, hit] at parsed
    subst form
    refine ⟨_,model.fixed _, .assign rfl read ?_⟩
    simp only [representation, word_exact, Option.map_some]
  case neg p i x a =>
    obtain ⟨e, hit, read⟩ := a
    simp [rhs, hit] at parsed
    subst form
    refine ⟨_,model.fixed _, .assign rfl (eval_sign read) ?_⟩
    rw [← unpack_negate, encode_unpack]
    rfl
  case ofInt i w p r a =>
    obtain ⟨e,_,_,hit,read,bits⟩ := a
    simp [rhs, hit] at parsed
    subst form
    have req : Calculation.request get p (.ofInt (.cast (.fixed r) e)) = some (.ofInt (r.decode w)) := by
      rw [Calculation.request,eval_cast read,←bits,Arithmetic.decode_encode]
      rfl
    simpa [branch, meaning] using computed (no := no) model req
  case convert p i x q a =>
    obtain ⟨e, hit, read⟩ := a
    simp [rhs, hit] at parsed
    subst form
    apply computed (call := .convert p x) model
    rw [Calculation.request, read_bits read]
    rfl
  case sqrt p i x a =>
    obtain ⟨e, hit, read⟩ := a
    simp [rhs, hit] at parsed
    subst form
    apply computed (call := .sqrt domain x) model
    rw [Calculation.request, read_bits read]
    rfl
  case binary p i x j y fn a b =>
    obtain ⟨lhs, left, first⟩ := a
    obtain ⟨rhs_, right, second⟩ := b
    simp [rhs, left, right] at parsed
    subst form
    apply computed (call := .binary fn x y) model
    rw [Calculation.request, converted_op, read_bits first, read_bits second]
    rfl
  case fma p i x j y k z a b c =>
    obtain ⟨_, l, first⟩ := a
    obtain ⟨_, r, second⟩ := b
    obtain ⟨_, s, third⟩ := c
    simp [rhs, l, r, s] at parsed
    subst form
    apply computed (call := .fma x y z) model
    rw [Calculation.request, read_bits first, read_bits second, read_bits third]
    rfl

end ViveProofs.Renderer.Floating
