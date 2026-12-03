-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Synchronous.Service

/-! The ordinary driver embeds into the callback-aware
    runner at the same instruction fuel, with identical
    outcomes and transport errors. -/
namespace Vive.Core.Reference.Provider.Synchronous

open Machine
open Replay (Request instruction)
variable {s : Service σ} {d : Driver σ}

theorem projection (d : Driver σ) : (lift d).ordinary = d := by
  funext decl args m h
  simp only [lift,Service.ordinary,bind,Except.bind,pure,Except.pure]
  cases r : d decl args m h with
  | error _ => rfl
  | ok pair => cases pair; rfl

theorem advance_lift (d : Driver σ) :
    (lift d).advance p policy f stack m h = (d.advance p policy f stack m h).map Subtype.val := by
  unfold Service.advance Driver.advance
  cases instruction p policy f stack m with
  | error _ => rfl
  | ok action =>
    cases action with
    | ordinary => rfl
    | ask req =>
      simp only [bind,Except.bind,pure,Except.pure,lift]
      repeat' first | rfl | contradiction | split | simp_all [respond,Except.map]
      all_goals subst_vars <;> simp_all
      rename_i eq
      rw [←eq.1,←eq.2]

theorem run_lift (d : Driver σ) :
    (lift d).run p policy fuel f ks m h = (d.run p policy fuel f ks m h).map Subtype.val := by
  induction fuel generalizing f ks m h with
  | zero => rfl
  | succ n ih =>
    rw [Service.run,Driver.run,advance_lift]
    cases d.advance p policy f ks m h with
    | error _ => rfl
    | ok x =>
      rcases x with ⟨⟨op,state⟩,step⟩
      cases op with
      | stop _ _ => rfl
      | next u ks mem =>
        simp only [Except.map,bind,Except.bind,pure,Except.pure,ih]
        cases d.run p policy n u ks mem state <;> rfl

theorem normal_reply (ok : s.ordinary leaf args m h = .ok (out,k)) :
    s leaf args m h = .ok (.returned out.ok out.slots,out.mem,k) := by
  unfold Service.ordinary at ok
  cases eq : s leaf args m h with
  | error _ => simp [eq,bind,Except.bind] at ok
  | ok res =>
    obtain ⟨answer,mem,next⟩ := res
    cases answer <;> simp only [eq,bind,Except.bind,pure,Except.pure] at ok
    · cases ok; rfl
    · contradiction

theorem Service.step (agree : s.ordinary.coherent) (st : Step p policy s.ordinary.oracle f ks m h n k) :
    s.advance p policy f ks m h = .ok (n,k) := by
  cases st with
  | ordinary ran => exact Service.local_ ran
  | foreign send =>
    cases send with
    | dispatch site prepared found native supplied =>
      obtain ⟨d,role,reply⟩ := supplied
      rw [agree _ _ _ role native] at reply
      let req : Request p f := ⟨_,_,_,_,_,_,_,_,_,_,site,prepared,found,native⟩
      exact Service.issued req (normal_reply reply)

end Vive.Core.Reference.Provider.Synchronous
