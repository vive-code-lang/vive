-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Replay

/-! A replay driver addressed by native binding supplies the same
    response for every declaration of that binding. Each completed
    relational execution then replays at all sufficiently large fuels. -/
namespace Vive.Core.Reference.Provider

def Driver.coherent (d : Driver σ) := ∀ q r leaf, q.nativeLeaf = some leaf → r.nativeLeaf = some leaf → d q = d r

theorem Step.advance {d : Driver σ} (agree : d.coherent) (s : Step p policy d.oracle f ks m a next b) :
    d.advance p policy f ks m a = .ok ⟨(next,b),s⟩ := by
  cases s with
  | ordinary ran =>
    unfold Driver.advance
    split <;> simp_all
    rename_i _ eq
    exact Except.ok.inj (eq.symm.trans ran)
  | foreign call =>
    have none := call.no_ordinary policy
    cases call with
    | dispatch site prepared found native supplied =>
      obtain ⟨proc,leaf,r⟩ := supplied
      rw [agree _ _ _ leaf native] at r
      unfold Driver.advance
      repeat' first | rfl | contradiction | split | simp_all
      rename_i bad
      exact bad _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

theorem Execution.replay {d : Driver σ} (agree : d.coherent) (run : Execution p policy d.oracle f ks m a result mem last) :
    ∃ need, ∀ fuel, need ≤ fuel → d.run p policy fuel f ks m a = .ok ⟨(result,mem,last),run⟩ := by
  induction run with
  | stop step =>
    refine ⟨1,?_⟩
    rintro (_|k) enough
    · omega
    simp [Driver.run,bind,Except.bind,pure,Except.pure,Functor.map,Except.map,step.advance agree]
  | next step tail ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|k) enough
    · omega
    simp [Driver.run,bind,Except.bind,pure,Except.pure,Functor.map,Except.map,step.advance agree,h k (by omega)]

theorem Driver.run_iff (d : Driver σ) (agree : d.coherent) :
    Execution p policy d.oracle f ks m state value mem next ↔
      ∃ n, (d.run p policy n f ks m state).map Subtype.val = .ok (value,mem,next) := by
  constructor
  · intro h
    obtain ⟨n,run⟩ := h.replay agree
    exact ⟨n,by rw [run n (by omega)]; rfl⟩
  · rintro ⟨n,ok⟩
    cases h : d.run p policy n f ks m state <;> simp [h,Except.map] at ok
    rename_i result
    have run := result.property
    rw [ok] at run
    exact run

end Vive.Core.Reference.Provider
