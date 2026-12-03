-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Synchronous.Ordinary

/-! A complete synchronous execution is either an ordinary
    provider execution or a finite ordinary prefix ending
    exactly at a request that reports a callback fault. -/
namespace Vive.Core.Reference.Provider.Synchronous

open Machine
open Replay (Request instruction)
variable {s : Service σ}

inductive Raised (s : Service σ) (p : Checked) (policy : RunPolicy) :
    Frame → List Continuation → Memory → σ → Stop → Memory → σ → Prop where
  | here (q : Request p f) (reply : s q.callee.decl q.values m h = .ok (.fault why,n,k)) :
      Raised s p policy f ks m h (.fault why) (disposed q ks n) k
  | before (step : Step p policy s.ordinary.oracle f ks m h (.next g ps n) a)
      (later : Raised s p policy g ps n a stop mem k) :
      Raised s p policy f ks m h stop mem k

theorem Raised.fault (r : Raised s p policy f ks m h stop mem k) : ∃ why, stop = .fault why := by
  induction r with | here => exact ⟨_,rfl⟩ | before _ _ ih => exact ih

def Runs (s : Service σ) (p : Checked) (policy : RunPolicy) (f : Frame) (ks : List Continuation)
    (m : Memory) (h : σ) (stop : Stop) (mem : Memory) (k : σ) :=
  Execution p policy s.ordinary.oracle f ks m h stop mem k ∨ Raised s p policy f ks m h stop mem k

theorem Service.effect (raw : s.advance p policy f ks m h = .ok (op,k)) :
    Step p policy s.ordinary.oracle f ks m h op k ∨
      ∃ why mem, op = .stop (.fault why) mem ∧ Raised s p policy f ks m h (.fault why) mem k := by
  unfold advance at raw
  cases loc : instruction p policy f ks m <;> simp only [loc,bind,Except.bind,pure,Except.pure] at raw
  · cases raw
  rename_i action
  cases action with
  | ordinary _ ran => cases raw; exact .inl (.ordinary ran)
  | ask q =>
    cases sent : s q.callee.decl q.values m h with
    | error _ => simp [sent] at raw
    | ok res =>
      obtain ⟨answer,mem,host⟩ := res
      simp only [sent] at raw
      cases raw
      cases answer with
      | returned tag slots =>
        have got : s.ordinary q.callee.decl q.values m h = .ok (⟨tag,slots,mem⟩,k) := by rw [ordinary,sent]; rfl
        exact .inl (.foreign (.dispatch q.site q.prepared q.found q.native ⟨q.callee.decl,q.native,got⟩))
      | fault why => exact .inr ⟨_,_,rfl,.here q sent⟩

theorem Service.sound (got : s.run p policy fuel f ks m h = .ok (stop,mem,k)) :
    Runs s p policy f ks m h stop mem k := by
  induction fuel generalizing f ks m h with
  | zero => cases got
  | succ n ih =>
    rw [run] at got
    obtain ⟨⟨event,host⟩,step,tail⟩ := Result.bind_ok got
    rcases Service.effect step with plain | ⟨why,mid,rfl,fault⟩
    · cases event with
      | stop answer after => cases tail; exact .inl (.stop plain)
      | next dest stack mid =>
        rcases ih tail with run|err
        · exact .inl (.next plain run)
        · exact .inr (.before plain err)
    · cases tail; exact .inr fault

theorem Service.returned (got : s.run p policy fuel f ks m h = .ok (.returned tag slots,mem,k)) :
    Execution p policy s.ordinary.oracle f ks m h (.returned tag slots) mem k := by
  rcases Service.sound got with ordinary | fault
  · exact ordinary
  obtain ⟨_,eq⟩ := fault.fault
  cases eq

end Vive.Core.Reference.Provider.Synchronous
