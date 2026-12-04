-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Stack
import Vive.Core.Reference.WorkerExecution
import ViveProofs.Scheduling.Admission.Dynamic.Passage

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)
open ParallelReturn (withCaller resumeCaller advance_with_caller)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}

namespace Engine

namespace Passage

theorem continuing (run : e.Passage p pol f ks x count result_ z) {y : Memory × σ}
    (step : e.step p pol f ks x.1 x.2 (.next g stack y.1) y.2) :
    ∃ n, count = n+1 ∧ e.Passage p pol g stack y n result_ z := by
  cases run with
  | stop last => cases (step.unique last).1
  | more first rest =>
    obtain ⟨same,suffix⟩ := first.unique step
    obtain ⟨rfl,rfl,mem⟩ := Machine.Next.next.inj same
    rw [←Prod.ext mem suffix]
    exact ⟨_,rfl,rest⟩

private theorem place (first : e.Passage p pol f ks x i exit_ y) (ret : exit_ = .returned tag slots)
    (rest : e.Passage p pol (resumeCaller saved tag slots) tail y j out z) :
    e.Passage p pol f (ks ++ saved :: tail) x (i+j) out z := by
  induction first with
  | stop last =>
    cases ret
    rw [Nat.add_comm 1]
    exact .more (last.under saved tail) rest
  | more step _ ih =>
    rw [Nat.succ_add]
    exact .more (step.under saved tail) (ih ret rest)

theorem attach (first : e.Passage p pol f [] x i (.returned tag slots) y)
    (rest : e.Passage p pol (resumeCaller saved tag slots) tail y j out z) :
    e.Passage p pol f (saved :: tail) x (i+j) out z := first.place rfl rest

private theorem separate (run : e.Passage p pol f whole x n result_ z) (where_ : whole = ks ++ saved :: stack)
    (ret : result_ = .returned tag slots) :
    ∃ i j ok out y, i+j = n ∧ e.Passage p pol f ks x i (.returned ok out) y ∧
      e.Passage p pol (resumeCaller saved ok out) stack y j result_ z := by
  induction run generalizing ks with
  | stop last =>
    rw [where_,ret] at last
    obtain ⟨next,_,same⟩ := inner last
    cases next with
    | next => cases same
    | stop exit_ _ => cases exit_ <;> cases same
  | @more f whole g childStack len result_ z x m one tail ih =>
    rw [where_] at one
    obtain ⟨next,step,eq⟩ := inner one
    cases next with
    | next frame before _ =>
      cases eq
      obtain ⟨i,j,ok,out,y,len,first,last⟩ := ih rfl ret
      exact ⟨i+1,j,ok,out,y,by omega,.more step first,last⟩
    | stop exit_ state =>
      cases exit_ <;> cases eq
      exact ⟨1,_,_,_,_,Nat.add_comm _ _,.stop step,tail⟩

theorem cut (run : e.Passage p pol f (saved :: stack) x n (.returned tag slots) z) :
    ∃ i j ok out y, i+j = n ∧ e.Passage p pol f [] x i (.returned ok out) y ∧
      e.Passage p pol (resumeCaller saved ok out) stack y j (.returned tag slots) z :=
  run.separate (ks := []) rfl rfl

end Passage

end Engine

theorem Transition.unique (a : Transition p pol f ks mem b out r) (h : Transition p pol f ks mem b next z) :
    out = next ∧ r = z :=
  Engine.step.unique (e := Engine.fixed) a h

theorem Transition.under (step : Transition p pol f ks mem b next r) (saved : Continuation) (tail : List Continuation) :
    Transition p pol f (ks ++ saved :: tail) mem b (withCaller saved tail next) r :=
  Engine.step.under (e := Engine.fixed) step saved tail

namespace Passage

theorem continuing (run : Passage p pol f ks x count result_ z) {y : State}
    (step : Transition p pol f ks x.1 x.2 (.next g stack y.1) y.2) :
    ∃ n, count = n+1 ∧ Passage p pol g stack y n result_ z :=
  Engine.Passage.continuing (e := Engine.fixed) run step

theorem attach (first : Passage p pol f [] x i (.returned tag slots) y)
    (rest : Passage p pol (resumeCaller saved tag slots) tail y j out z) :
    Passage p pol f (saved :: tail) x (i+j) out z :=
  Engine.Passage.attach (e := Engine.fixed) first rest

theorem cut (run : Passage p pol f (saved :: stack) x n (.returned tag slots) z) :
    ∃ i j ok out y, i+j = n ∧ Passage p pol f [] x i (.returned ok out) y ∧
      Passage p pol (resumeCaller saved ok out) stack y j (.returned tag slots) z :=
  Engine.Passage.cut (e := Engine.fixed) run

end Passage

end ViveProofs.Scheduling.Admission.Dynamic
