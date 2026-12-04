-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Tables

/-! Value declarations and their layout cache preserve the
    entering resident roles and parent contracts. -/
namespace ViveProofs.Effects.Environment.Declarations
open Vive.Surface
open Vive.Core.Result (bind_ok)

def roles (e : TypeEnv) := (e.residents,e.residentInputs)

private theorem hold {f : TypeEnv → α → TypeEnv} (step : ∀ e x, roles (f e x) = roles e) (xs : List α) (init : TypeEnv) :
    roles (xs.foldl f init) = roles init := by
  induction xs generalizing init with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,ih,step]

theorem fixed (ok : compute start_ gs = .ok out) : roles out = roles start_ := by
  have words (e) (n) : roles (word e n) = roles e := by unfold word; split <;> rfl
  have names (e) (v) : roles (declare e v) = roles e := by cases v <;> rfl
  have fields (e) (v) : roles (install e v) = roles e := by cases v <;> rfl
  have claim (e) (g) : roles (announce e g) = roles e := hold names g.values e
  have forms (e) (g) : roles (fill e g) = roles e := (hold fields ..).trans (hold words ..)
  unfold compute at ok
  dsimp only at ok
  cases hit : Layout.layoutValues (populate start_ gs) <;> rw [hit] at ok
  · cases ok
  cases Except.ok.inj ok
  change roles (populate start_ gs) = _
  rw [populate,hold forms,hold claim]
  rfl

end ViveProofs.Effects.Environment.Declarations
