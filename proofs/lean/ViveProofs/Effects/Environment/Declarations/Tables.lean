-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Fold

/-! All source type tables, including stored layouts, follow
    from the value declarations and the framed result names of
    each unit. Source locations and statement bodies may vary. -/
namespace ViveProofs.Effects.Environment.Declarations
open Vive.Surface
open Vive.Core.Result (bind_ok)

theorem validated (ok : Layout.validate us e = .ok out) :
    ∃ ls, Layout.layoutValues e = .ok ls ∧ out = {e with layouts := ls} := by
  unfold Layout.validate at ok
  cases hit : Layout.layoutValues e <;> simp only [hit,pure_bind] at ok
  · obtain ⟨_,bad,_⟩ := bind_ok ok
    cases bad
  repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
  exact ⟨_,rfl,(Except.ok.inj ok).symm⟩

theorem independent (e) : Layout.layoutValues (erase e) = Layout.layoutValues e := rfl

def compute (imports : TypeEnv) (gs : List Group) : Except Layout.Rejection TypeEnv := do
  let base := populate imports gs
  let layouts ← Layout.layoutValues base
  return {base with layouts}

theorem environment (ok : Elaboration.environment us imports = .ok out) : compute imports (groups us) = .ok (erase out) := by
  obtain ⟨e,seed,finish⟩ := bind_ok ok
  obtain ⟨ls,get,rfl⟩ := validated finish
  unfold compute
  rw [←loaded seed]
  dsimp only
  rw [independent,get]
  rfl

theorem equal (same : groups us = groups vs) (x : Elaboration.environment us imports = .ok a)
    (y : Elaboration.environment vs imports = .ok b) : erase a = erase b := by
  have one := environment x
  rw [same,environment y] at one
  exact Except.ok.inj one.symm

end ViveProofs.Effects.Environment.Declarations
