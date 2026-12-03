-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Updates
import Vive.Core.Reference.FrameOccupancy.Growth

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation)
open FrameOccupancy.Composition (Reserve reserve_step)

variable {ss : Slots} {a b : Activation} {i realm : Nat} {out : Effect}

theorem reserve_retains (event : Reserve policy ss m i out) : Retains ss out.slots := by
  cases event with
  | unchanged | refused => exact .same _
  | @grown v old grow n _ held expr larger _ =>
    cases v <;> simp [Value.growth] at expr
    all_goals obtain ⟨rfl,rfl⟩ := expr
    case owner.intro =>
      exact .set (.replace (FrameOccupancy.Composition.source_slot held) (by simp [IndexedBuffer.extend]))
    all_goals exact .set (by simp [Grows])

theorem reserve_prefix (event : Reserve policy ss m i out) (found : ss[i]! = some (.owner token xs)) :
    ∃ tail, out.slots[i]! = some (.owner token (xs ++ tail)) := by
  cases event with
  | unchanged | refused => exact ⟨#[],by simpa⟩
  | @grown v old grow n _ held expr _ _ =>
    cases Option.some.inj ((FrameOccupancy.Composition.source_slot held).symm.trans found)
    cases expr
    exact ⟨Array.replicate (n-xs.size) 0,by
      simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Ownership.inFrame found,IndexedBuffer.extend]⟩

theorem reserve_effect (site : a.frame.proc.code[a.frame.pc]? = some (.step (.reserve i cap) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (.active b,z)) :
    b.banks = a.banks ∧ ∃ out, Reserve policy a.frame.slots w.memory i out ∧ b.frame.slots = out.slots := by
  cases raw : runOp policy a.frame.slots w.memory (.reserve i cap) <;>
    simp [Scheduler.active,Scheduler.advanceFrame,Interleaving.hit site,Scheduler.allocation?,
      Machine.advance,site,raw,bind,Except.bind,pure,Except.pure] at ran
  all_goals repeat' first
    | cases ran <;> first | exact ⟨rfl,_,reserve_step raw,rfl⟩ | exact ⟨rfl,_,.unchanged,rfl⟩
    | split at ran

/-- An owner reservation extends the same array. Existing offsets keep
    their values under growth, refusal and scheduler denial. -/
theorem Locates.reserve (loc : Locates key realm a i token xs)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.reserve i cap) y n))
    (ran : Scheduler.active p cfg policy a w = .ok (.active b,z)) :
    ∃ tail, Locates key realm b i token (xs ++ tail) := by
  obtain ⟨banks,_,event,slots⟩ := reserve_effect site ran
  obtain ⟨tail,payload⟩ := reserve_prefix event loc.backing
  exact ⟨tail,loc.updated (by simp) (by rw [banks]) (by rwa [slots])⟩

end Vive.Core.Reference.BankLifetime
