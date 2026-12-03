-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Agreement

/-!
# Realizing a requested result with a uniform quiet-NaN payload

`payload` extracts a quiet encoding at either precision from
a single natural number, with the canonical pattern as its
default. `Uniform` allows the mathematical result and selects
that payload at any invalid arithmetic operation. Given an
allowed final result, `Calculates.enforce` supplies a choice
which forces it for the entire expression. The operand
agreement theorem handles repeated intermediate values.
A final sign reversal passes its desired input back to the
preceding expression. The selected choice works at both
precisions throughout a calculation.
-/

namespace ViveProofs.Arithmetic.Floating

open Vive.IEEE (Precision Raw decode quietNaN)
open Vive.Compiler.Correspondence.Conversion (FloatTerm)
variable {p : Precision} {a b : Raw p} {k : Nat}

def payload (k : Nat) (p : Precision) :=
  let raw := BitVec.ofNat p.width k
  if quiet (decode p raw) then raw else quietNaN p

theorem payload_quiet (k : Nat) (p : Precision) : Quiet p (payload k p) := by
  unfold payload
  dsimp only
  split
  · exact (quiet_iff ..).mp ‹_›
  · exact canonical_quiet p

theorem payload_match (h : Quiet p a) : payload a.toNat p = a := by
  simp [payload, quiet_iff, h]

def Uniform (k : Nat) : RoundingRule := fun p x bits =>
  x.permitted p bits ∧ (Quiet p bits → bits = payload k p)

theorem Root.uniform (ref : Root.bits p x a) (valid : x.valid p) (k : Nat) : ∃ b, Uniform k p x b := by
  by_cases nan : IsNaN p a
  · exact ⟨_, (Root.admits ref valid).mpr (.inl ⟨nan,payload_quiet k p⟩), fun _ => rfl⟩
  · exact ⟨a, Root.allows ref, fun q => (nan q.1).elim⟩

theorem Calculates.uniform_allowed (h : Calculates (Uniform k) vars p t a) : Calculates Root.permitted vars p t a :=
  h.relax (fun pick => pick.1)

private def rounds : FloatTerm → Bool
  | .pattern _ | .neg _ => false
  | _ => true

private theorem desired (h : Calculates (Uniform k) vars p t a) (round : rounds t) (q : Quiet p a) : a = payload k p := by
  cases h <;> try contradiction
  all_goals rename_i pick
  all_goals exact pick.2 q

private theorem forced (r : rounds t) (h : Calculates Root.permitted vars p t a)
    (picked : Calculates (Uniform a.toNat) vars p t b) : b = a := by
  rcases picked.uniform_allowed.agree h with equal | ⟨q, want⟩
  · exact equal
  · exact (desired picked r q).trans (payload_match want)

theorem Calculates.enforce (h : Calculates Root.permitted vars p t a) :
    ∃ k, ∀ b, Calculates (Uniform k) vars p t b → b = a := by
  induction t generalizing p a with
  | pattern =>
    refine ⟨0, fun _ other => ?_⟩
    cases h
    cases other
    rfl
  | neg t ih =>
    cases h with
    | neg arg =>
      obtain ⟨k, force⟩ := ih arg
      refine ⟨k, fun _ other => ?_⟩
      cases other with
      | neg picked => rw [force _ picked]
  | ofWord | convert | sqrt | binary | fma => exact ⟨a.toNat, fun _ candidate => forced rfl h candidate⟩

def Chooses (rule : RoundingRule) (pred : Prediction) (v : Option Vive.Core.Reference.Value) : Prop :=
  match pred with
  | .fixed x => v = x
  | .rounded p x => ∃ bits, v = some (.fp p bits) ∧ rule p x bits

theorem Chooses.any (pred : Prediction) : Chooses Root.permitted pred v ↔ pred.permitted v := by cases pred <;> rfl

theorem Chooses.allows (h : Chooses (Uniform k) pred v) : pred.permitted v := by
  cases pred with
  | fixed => exact h
  | rounded =>
    obtain ⟨_,rfl,val,_⟩ := h
    exact ⟨_,rfl,val⟩

theorem Inputs.uniform (input : Inputs slots op pred) (k : Nat) : ∃ v, Chooses (Uniform k) pred v := by
  obtain ⟨_,_,ref⟩ := input.runs
  cases pred with
  | fixed x => exact ⟨x,rfl⟩
  | rounded p x =>
    obtain ⟨_,_,r⟩ := ref
    obtain ⟨bits,pick⟩ := Root.uniform r input.valid k
    exact ⟨_,bits,rfl,pick⟩

end ViveProofs.Arithmetic.Floating
