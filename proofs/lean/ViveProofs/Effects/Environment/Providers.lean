-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Prepare
import Vive.Surface.Ownership.Signatures
import Vive.Core.Result

/-! Resident acquisition and provider binding change the resident
    and carrier plans. The signature table supplied to these passes
    is the table read by the ordinary procedure checker. -/
namespace ViveProofs.Effects.Environment
open Vive.Surface
open Vive.Core.Result (bind_ok)

private theorem branch {p : Prop} [Decidable p] {x y z : α} (h : (if p then x else y) = z) : x = z ∨ y = z := by
  split at h <;> first | exact .inl h | exact .inr h

theorem residents (run : Provider.prepareResidents c units env decls = .ok (out,plans)) :
    ∃ rs ps, out = {env with residents := rs,residentProducers := ps} := by
  unfold Provider.prepareResidents at run
  change (if _ then pure (env,{}) else _) = (.ok (out,plans) : Except String _) at run
  rcases branch run with run|run
  · obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj run)
    exact ⟨_,_,rfl⟩
  repeat' obtain ⟨_,_,run⟩ := bind_ok run
  have eq := (Prod.mk.inj (Except.ok.inj run)).1
  rw [←eq]
  exact ⟨_,_,rfl⟩

theorem carriers (env : TypeEnv) (held) : (Ownership.reserveCarriers env held).signatures = env.signatures := rfl

theorem prepared (ok : Provider.prepare c units env excluded = .ok (out,plans)) : out.signatures = env.signatures := by
  unfold Provider.prepare at ok
  obtain ⟨decls,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨⟨e,p⟩,read,ok⟩ := bind_ok ok
  obtain ⟨rs,ps,rfl⟩ := residents read
  repeat' first | obtain ⟨_,_,ok⟩ := bind_ok ok | contradiction | (dsimp only at ok; split at ok)
  all_goals rw [←(Prod.mk.inj (Except.ok.inj ok)).1,carriers]

theorem provider (ok : Provider.prepareModule units env catalog excluded = .ok (out,plans)) :
    out.signatures = env.signatures := by
  unfold Provider.prepareModule at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases catalog
  · repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
    rw [←(Prod.mk.inj (Except.ok.inj ok)).1]
  · exact prepared (by simpa using ok)

theorem imported (ok : Ownership.Signatures.imported env ps = .ok out) :
    ∃ loans, out = {env with residentInputs := loans} := by
  unfold Ownership.Signatures.imported at ok
  obtain ⟨ls,_,ok⟩ := bind_ok ok
  exact ⟨ls,(Except.ok.inj ok).symm⟩

end ViveProofs.Effects.Environment
