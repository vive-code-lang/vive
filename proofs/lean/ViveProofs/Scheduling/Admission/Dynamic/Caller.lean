-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.WorkerExecution
import ViveProofs.Scheduling.Admission.Dynamic.Passage

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {p : Checked} {pol : RunPolicy} {f : Frame}
open ParallelReturn (withCaller resumeCaller advance_with_caller)

theorem Transition.unique (a : Transition p pol f ks mem b out r) (h : Transition p pol f ks mem b next z) :
    out = next ∧ r = z :=
  ⟨Except.ok.inj (a.1.symm.trans h.1),a.2.trans h.2.symm⟩

theorem Transition.under (step : Transition p pol f ks mem b next r) (saved : Continuation) (tail : List Continuation) :
    Transition p pol f (ks ++ saved :: tail) mem b (withCaller saved tail next) r :=
  ⟨by rw [advance_with_caller,step.1]; rfl,step.2⟩

private theorem inner (step : Transition p pol f (ks ++ saved :: tail) mem b next r) :
    ∃ out, Transition p pol f ks mem b out r ∧ withCaller saved tail out = next := by
  obtain ⟨edge,bits⟩ := step
  rw [advance_with_caller] at edge
  cases h : Machine.advance p (mode pol f b) f ks mem <;> rw [h] at edge
  · contradiction
  exact ⟨_,⟨h,bits⟩,Except.ok.inj edge⟩

namespace Passage

theorem continuing (run : Passage p pol f ks x count result_ z) {y : State}
    (step : Transition p pol f ks x.1 x.2 (.next g stack y.1) y.2) :
    ∃ n, count = n+1 ∧ Passage p pol g stack y n result_ z := by
  cases run with
  | stop last => cases (step.unique last).1
  | more first rest =>
    obtain ⟨same,suffix⟩ := first.unique step
    obtain ⟨rfl,rfl,mem⟩ := Machine.Next.next.inj same
    rw [←Prod.ext mem suffix]
    exact ⟨_,rfl,rest⟩

private theorem place (first : Passage p pol f ks x i answer y) (ret : answer = .returned tag slots)
    (rest : Passage p pol (resumeCaller saved tag slots) tail y j out z) :
    Passage p pol f (ks ++ saved :: tail) x (i+j) out z := by
  induction first with
  | stop last =>
    cases ret
    rw [Nat.add_comm 1]
    exact .more (last.under saved tail) rest
  | more step _ ih =>
    rw [Nat.succ_add]
    exact .more (step.under saved tail) (ih ret rest)

theorem attach (first : Passage p pol f [] x i (.returned tag slots) y)
    (rest : Passage p pol (resumeCaller saved tag slots) tail y j out z) :
    Passage p pol f (saved :: tail) x (i+j) out z := first.place rfl rest

private theorem separate (run : Passage p pol f whole x n result_ z) (where_ : whole = ks ++ saved :: stack)
    (ret : result_ = .returned tag slots) :
    ∃ i j ok out y, i+j = n ∧ Passage p pol f ks x i (.returned ok out) y ∧
      Passage p pol (resumeCaller saved ok out) stack y j result_ z := by
  induction run generalizing ks with
  | stop last =>
    rw [where_,ret] at last
    obtain ⟨next,_,same⟩ := inner last
    cases next with
    | next => cases same
    | stop answer _ => cases answer <;> cases same
  | @more f whole g childStack len result_ z x m one tail ih =>
    rw [where_] at one
    obtain ⟨next,step,eq⟩ := inner one
    cases next with
    | next frame before _ =>
      cases eq
      obtain ⟨i,j,ok,out,y,len,first,last⟩ := ih rfl ret
      exact ⟨i+1,j,ok,out,y,by omega,.more step first,last⟩
    | stop answer state =>
      cases answer <;> cases eq
      exact ⟨1,_,_,_,_,Nat.add_comm _ _,.stop step,tail⟩

theorem cut (run : Passage p pol f (saved :: stack) x n (.returned tag slots) z) :
    ∃ i j ok out y, i+j = n ∧ Passage p pol f [] x i (.returned ok out) y ∧
      Passage p pol (resumeCaller saved ok out) stack y j (.returned tag slots) z :=
  run.separate (ks := []) rfl rfl

end Passage

end ViveProofs.Scheduling.Admission.Dynamic
