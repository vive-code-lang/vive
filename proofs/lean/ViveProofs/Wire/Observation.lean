-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Transport

/-! A successful standalone observation has a single scalar Core word
    among its rows. The result type selects the interpretation of its bits. -/

namespace ViveProofs.Wire
open Lean Vive.Surface Vive.Surface.Driver Vive.Core

def success (v : Json) := json [("status","ok"),("value",v)]

/-- Interpret the scalar projection of an external Core observation. -/
def observed (types : TypeEnv) (result : Vive.Surface.Ty) (raw : Json) : Except String Json := do
  match ← raw.getObjValAs? String "status" with
  | "err" => observeScalar types result false []
  | "ok" =>
    let rows ← (← raw.getObjVal? "rows").getArr?
    let values := rows.filterMap fun row => (row.getObjValAs? Nat "word").toOption
    observeScalar types result true values.toList
  | _ => throw "unexpected Core result status"

theorem success_value (v : Json) : (success v).getObjVal? "value" = .ok v := by rfl

theorem success_inj (h : success u = success v) : u = v :=
  Except.ok.inj ((success_value u).symm.trans (h ▸ success_value v))

def Observes (raw : Json) (w : UInt64) : Prop :=
  raw.getObjValAs? String "status" = .ok "ok" ∧
  ∃ rows, raw.getObjVal? "rows" = .ok (.arr rows) ∧
    (rows.filterMap fun row => (row.getObjValAs? Nat "word").toOption) = #[w.toNat]

/-- A Core response containing exactly one returned word. -/
def response (w : UInt64) := json [("status","ok"),("rows", .arr #[json [("word", toJson w.toNat)]])]

theorem response_observes (w : UInt64) : Observes (response w) w := by
  refine ⟨rfl, #[json [("word", toJson w.toNat)]], rfl, ?_⟩
  rfl

theorem observed_refusal {raw : Json} (h : raw.getObjValAs? String "status" = .ok "err") :
    observed types ty raw = .ok (json [("status","trap")]) := by
  delta observed
  rw [h]
  rfl

theorem observed_value (h : Observes raw w) :
    observed env ty raw = success <$> observeWord env ty w.toNat := by
  obtain ⟨st, rows, hr, hw⟩ := h
  delta observed
  rw [st, hr]
  dsimp only [bind, Except.bind, pure, Except.pure, Json.getArr?]
  rw [hw]
  rfl

private theorem observeWord_bool (env : TypeEnv) (n : Nat) :
    observeWord env (.named "Bool") n =
      if n ≤ 1 then .ok (.bool (n == 1)) else .error "invalid Bool result from Core" := by
  by_cases h : n ≤ 1 <;> simp [observeWord, h, ← Nat.not_le] <;> rfl

private theorem observeWord_int {env : TypeEnv} (ht : ty ≠ .named "Bool")
    (hd : env.domain ty = some d) (w : UInt64) :
    observeWord env ty w.toNat = .ok (integerJson (decoded d w)) := by
  simp [observeWord, ht, hd, decoded]
  rfl

theorem Binding.observe (h : Binding env ty v w) : observeWord env ty w.toNat = .ok v := by
  unfold Binding at h
  split at h <;> rename_i ht
  · obtain ⟨b, rfl, rfl⟩ := h
    subst ty
    rw [observeWord_bool]
    cases b <;> rfl
  · obtain ⟨d, n, hd, fit, shape, rfl⟩ := h
    rw [observeWord_int ht hd, fit.decoded_word, (integerJson_iff ..).mp shape]

theorem observeWord_iff {env : TypeEnv} (scalar : env.isScalar ty) (w : UInt64) :
    observeWord env ty w.toNat = .ok v ↔ Binding env ty v w := by
  refine ⟨?_, Binding.observe⟩
  intro ok
  unfold Binding
  by_cases ht : ty = .named "Bool"
  · rw [if_pos ht]
    rw [ht, observeWord_bool] at ok
    split at ok
    · rename_i small
      cases ok
      refine ⟨_, rfl, UInt64.toNat_inj.mp ?_⟩
      have values : w.toNat = 0 ∨ w.toNat = 1 := by omega
      rcases values with zero | one <;> simp [*]
    · contradiction
  · rw [if_neg ht]
    have hd : (env.domain ty).isSome := by simpa [TypeEnv.isScalar, ht] using scalar
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp hd
    rw [observeWord_int ht hd] at ok
    exact ⟨d, decoded d w, hd, decoded_fits d w, (integerJson_iff ..).2 (Except.ok.inj ok).symm,
      (word_decoded d w).symm⟩

theorem observed_iff {env : TypeEnv} (scalar : env.isScalar ty) (raw : Observes obj w) :
    observed env ty obj = .ok (success v) ↔ Binding env ty v w := by
  rw [observed_value raw, ← observeWord_iff scalar]
  cases observeWord env ty w.toNat with
  | error e => constructor <;> intro h <;> contradiction
  | ok u =>
    change Except.ok (success u) = Except.ok (success v) ↔ _
    rw [Except.ok.injEq, Except.ok.injEq]
    exact ⟨success_inj, congrArg success⟩

/-- The returned JSON and the accepted input have exactly the same representation
    when the entry returns the bound word under the same scalar type. -/
theorem roundTrip {env : TypeEnv} (scalar : env.isScalar ty) (raw : Observes obj w) :
    observed env ty obj = .ok (success v) ↔ bindWord env path site name ty v = .ok w :=
  (observed_iff scalar raw).trans (bindWord_iff ..).symm

/-- The in-process projection uses the same exact JSON encoding. -/
theorem scalar_roundTrip {env : TypeEnv} (scalar : env.isScalar ty) (w : UInt64) :
    observeScalar env ty true [w.toNat] = .ok (success v) ↔ bindWord env path site name ty v = .ok w :=
  roundTrip scalar (response_observes w)

end ViveProofs.Wire
