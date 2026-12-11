-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Integer
import ViveProofs.Arithmetic.Representation

/-! Input admission and conversion between mathematical values and Core words. -/

namespace ViveProofs.Wire
open Lean Vive.Surface Vive.Surface.Driver
open Vive.Core (intWord)

/-- A declared lower bound selects the signed or unsigned 64-bit carrier. -/
def Fits (d : NumericDomain) (n : Int) : Prop :=
  if d.lower < 0 then -(2^63) ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n < 2^64

def decoded (d : NumericDomain) (w : UInt64) : Int :=
  if d.lower < 0 ∧ 2^63 ≤ w.toNat then (w.toNat : Int) - 2^64 else (w.toNat : Int)

theorem Fits.word (h : Fits d n) : InWord n := by
  unfold Fits at h
  unfold InWord
  split at h <;> omega

theorem decoded_fits (d : NumericDomain) (w : UInt64) : Fits d (decoded d w) := by
  have bound := w.toNat_lt
  unfold decoded Fits
  split <;> split <;> omega

theorem word_decoded (d : NumericDomain) (w : UInt64) : intWord (decoded d w) = w := by
  apply UInt64.toNat_inj.mp
  rw [Arithmetic.encode_nat]
  have bound := w.toNat_lt
  unfold decoded
  split <;> omega

theorem Fits.decoded_word (h : Fits d n) : decoded d (intWord n) = n := by
  unfold Fits at h
  unfold decoded
  rw [Arithmetic.encode_nat]
  split at h <;> split <;> omega

/-- The same relation describes both directions of scalar transport. -/
def Binding (types : TypeEnv) (ty : Ty) (v : Json) (w : UInt64) : Prop :=
  if ty = .named "Bool" then ∃ b, v = .bool b ∧ w = if b then 1 else 0
  else ∃ d n, types.domain ty = some d ∧ Fits d n ∧ Integer n v ∧ w = intWord n

theorem Binding.scalar (h : Binding env ty v w) : env.isScalar ty := by
  unfold Binding at h
  split at h
  · simp [TypeEnv.isScalar, *]
  · obtain ⟨d, _, hd, _⟩ := h
    simp [TypeEnv.isScalar, hd]

theorem Binding.unique (a : Binding env ty v w) (b : Binding env ty u w) : v = u := by
  unfold Binding at a b
  split at a <;> rename_i ht
  · rw [if_pos ht] at b
    obtain ⟨b₁, rfl, rfl⟩ := a
    obtain ⟨b₂, rfl, eq⟩ := b
    cases b₁ <;> cases b₂ <;> simp_all
  · rw [if_neg ht] at b
    obtain ⟨d, m, hd, fm, hm, rfl⟩ := a
    obtain ⟨e, n, he, fn, hn, eq⟩ := b
    have : d = e := Option.some.inj (hd.symm.trans he)
    subst e
    have : m = n := by rw [← fm.decoded_word, eq, fn.decoded_word]
    subst n
    exact ((integerJson_iff ..).1 hm).trans ((integerJson_iff ..).1 hn).symm

private theorem bound_test (d : NumericDomain) (n : Int) :
    ((if d.lower < 0 then -(2^63) else 0) ≤ n ∧
      n ≤ (if d.lower < 0 then 2^63-1 else 2^64-1)) ↔ Fits d n := by
  unfold Fits
  split <;> omega

private theorem bind_numeric (domain : env.domain ty = some d) (ht : ty ≠ .named "Bool")
    (read : inputInteger? v = some n) :
    bindWord env path site name ty v = .ok w ↔ Fits d n ∧ w = intWord n := by
  have cond : (decide ((if d.lower < 0 then -(2^63) else 0) ≤ n) &&
      decide (n ≤ (if d.lower < 0 then 2^63-1 else 2^64-1))) = true ↔ Fits d n := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bound_test]
  simp only [bindWord, beq_iff_eq, ht, ↓reduceIte, domain, read]
  by_cases hf : Fits d n
  · rw [if_pos (cond.mpr hf)]
    change Except.ok (intWord n) = Except.ok w ↔ _
    simp only [hf, true_and, Except.ok.injEq, eq_comm]
  · rw [if_neg (fun h => hf (cond.mp h))]
    simp only [hf, false_and, iff_false]
    intro err
    contradiction

theorem bindWord_iff (env : TypeEnv) (path : String) (site : Site) (name : String) (ty : Ty) (v : Json) (w : UInt64) :
    bindWord env path site name ty v = .ok w ↔ Binding env ty v w := by
  unfold Binding
  by_cases ht : ty = .named "Bool"
  · cases v <;> simp [bindWord, ht, pure, Except.pure, eq_comm] <;> intro err <;> contradiction
  rw [if_neg ht]
  constructor
  · intro ok
    cases hd : env.domain ty with
    | none => simp [bindWord, ht, hd, failAt] at ok
    | some d =>
      cases hr : inputInteger? v with
      | none => simp [bindWord, ht, hd, hr] at ok; contradiction
      | some n =>
        obtain ⟨fits, hw⟩ := (bind_numeric hd ht hr).1 ok
        exact ⟨d, n, rfl, fits, ((inputInteger_iff ..).1 hr).1, hw⟩
  · rintro ⟨d,n,hd,fit,shape,rfl⟩
    exact (bind_numeric hd ht ((inputInteger_iff ..).2 ⟨shape, fit.word⟩)).2 ⟨fit, rfl⟩

end ViveProofs.Wire
