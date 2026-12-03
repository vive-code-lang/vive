-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Interruption

/-!
# Following an interruption under a saved caller

A blocked callee keeps its callers suspended. A fault releases
their held values in stack order. If the callee returns before
the interruption, the shorter interrupted suffix starts at the
actual caller resumed with that reply.
-/
namespace Vive.Core.Reference.Provider

open Machine
open ParallelReturn (resumeCaller withCaller unwind)

variable {p : Checked} {policy : RunPolicy} {oracle : Oracle σ}

theorem Blocked.under_iff :
    Blocked p policy oracle f (ks ++ saved :: tail) m h ↔ Blocked p policy oracle f ks m h := by
  constructor
  · intro no _ _ step; exact no (step.under saved tail)
  · intro no _ _ step
    obtain ⟨_,one,_⟩ := Step.under_iff.mp step
    exact no one

theorem Interrupts.under (run : Interrupts p policy oracle fuel f ks m h cause n k) (saved : Continuation) (tail : List Continuation) :
    Interrupts p policy oracle fuel f (ks ++ saved :: tail) m h cause (cause.settle (saved :: tail) n) k := by
  induction run with
  | fault stop => exact .fault (stop.under saved tail)
  | blocked no => exact .blocked (Blocked.under_iff.mpr no)
  | next first _ ih => exact .next (first.under saved tail) ih

theorem Interrupted.under (run : Interrupted p policy oracle f ks m h cause n k) (tail : List Continuation) :
    Interrupted p policy oracle f (ks ++ tail) m h cause (cause.settle tail n) k := by
  cases tail with
  | nil => simpa
  | cons saved more =>
    obtain ⟨fuel,issue⟩ := run
    exact ⟨fuel,issue.under saved more⟩

def Resumed (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (fuel : Nat)
    (f : Frame) (ks : List Continuation) (m : Memory) (h : σ) (saved : Continuation) (tail : List Continuation)
    (cause : Incident) (n : Memory) (k : σ) :=
  ∃ ok out mem host shorter, Execution p policy oracle f ks m h (.returned ok out) mem host ∧
    shorter < fuel ∧ Interrupts p policy oracle shorter (resumeCaller saved ok out) tail mem host cause n k

private theorem splitCaller (run : Interrupts p policy oracle fuel f ls m h cause n k)
    (edge : ls = ks ++ saved :: tail) :
    (∃ mem, Interrupts p policy oracle fuel f ks m h cause mem k ∧ n = cause.settle (saved :: tail) mem) ∨
      Resumed p policy oracle fuel f ks m h saved tail cause n k := by
  induction run generalizing ks with
  | blocked no =>
    rw [edge] at no
    exact .inl ⟨_,.blocked (Blocked.under_iff.mp no),rfl⟩
  | fault stop =>
    rw [edge] at stop
    obtain ⟨inner,one,same⟩ := Step.under_iff.mp stop
    cases inner with
    | next => cases same
    | stop reason mem =>
      cases reason <;> cases same
      exact .inl ⟨_,.fault one,rfl⟩
  | next first later ih =>
    rw [edge] at first
    obtain ⟨inner,one,same⟩ := Step.under_iff.mp first
    cases inner with
    | next =>
      cases same
      rcases ih rfl with ⟨mem,issue,final⟩ | ⟨ok,out,mem,state,n,ret,lt,issue⟩
      · exact .inl ⟨mem,.next one issue,final⟩
      · exact .inr ⟨ok,out,mem,state,n,.next one ret,by omega,issue⟩
    | stop reason mem =>
      cases reason <;> cases same
      exact .inr ⟨_,_,_,_,_,.stop one,by omega,later⟩

theorem Interrupts.split (run : Interrupts p policy oracle fuel f (ks ++ saved :: tail) m h cause n k) :
    (∃ mem, Interrupts p policy oracle fuel f ks m h cause mem k ∧ n = cause.settle (saved :: tail) mem) ∨
      Resumed p policy oracle fuel f ks m h saved tail cause n k :=
  splitCaller run rfl

theorem Interrupts.ordinary (run : Interrupts p policy oracle fuel f ks m h cause n k)
    (ran : Machine.advance p policy f ks m = .ok (.next g ls b)) :
    ∃ lower, lower < fuel ∧ Interrupts p policy oracle lower g ls b h cause n k := by
  cases run with
  | blocked no => exact (no (.ordinary ran)).elim
  | fault step =>
    cases step with
    | ordinary raw => cases Except.ok.inj (raw.symm.trans ran)
    | foreign call => exact (call.no_ordinary _ _ ran).elim
  | next first later =>
    cases first with
    | ordinary raw => cases Except.ok.inj (raw.symm.trans ran); exact ⟨_,by omega,later⟩
    | foreign call => exact (call.no_ordinary _ _ ran).elim

theorem Interrupts.noReturn (run : Interrupts p policy oracle fuel f ks m h cause n k)
    (ran : Machine.advance p policy f ks m = .ok (.stop (.returned ok slots) m)) : False := by
  cases run with
  | blocked no => exact no (.ordinary ran)
  | fault stop =>
    cases stop with
    | ordinary raw => cases Except.ok.inj (raw.symm.trans ran)
    | foreign call => exact call.no_ordinary _ _ ran
  | next step _ =>
    cases step with
    | ordinary raw => cases Except.ok.inj (raw.symm.trans ran)
    | foreign call => exact call.no_ordinary _ _ ran

end Vive.Core.Reference.Provider
