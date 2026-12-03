-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Pull

/-! The global chronology uses the same operation and answer
    observations as the tree of calls. It threads shared memory
    and provider state through each recorded transition. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

inductive Flow (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (policy : RunPolicy) :
    Memory → σ → List α → Memory → σ → Prop where
  | nil : Flow o d p policy m h [] m h
  | op (action : Change policy decl slots m op out) (tail : Flow o d p policy out.mem h log n k) :
    Flow o d p policy m h (o.operation op slots m out ++ log) n k
  | wait (found : Machine.findProc p name = .ok q) (native : q.decl.nativeLeaf = some leaf)
      (issued : d q.decl args m h = .ok (none,mid)) (tail : Flow o d p policy m mid log n k) :
    Flow o d p policy m h log n k
  | reply (found : Machine.findProc p name = .ok q) (native : q.decl.nativeLeaf = some leaf)
      (issued : d q.decl args m h = .ok (some out,mid)) (tail : Flow o d p policy out.mem mid log n k) :
    Flow o d p policy m h (o.answer q.decl args m out ++ log) n k

theorem Flow.append (first : Flow o d p policy m h xs n k) (second : Flow o d p policy n k ys r z) :
    Flow o d p policy m h (xs ++ ys) r z := by
  induction first with
  | nil => exact second
  | op act _ ih => rw [List.append_assoc]; exact .op act (ih second)
  | wait found leaf sent _ ih => exact .wait found leaf sent (ih second)
  | reply found leaf sent _ ih => rw [List.append_assoc]; exact .reply found leaf sent (ih second)

private theorem local_ (step : Machine.advance p policy f ks m = .ok (.next f' ks' n)) :
    Flow o d p policy m h (o.frame policy f m) n h := by
  cases ks <;> cases InstructionStep.observed step
  case nil.op site raw | cons.op site raw =>
    simp only [Observe.frame,site,raw,Except.toOption,Option.elim_some]
    rw [←List.append_nil (o.operation ..)]
    exact .op (.value (d := f.proc.decl) raw) .nil
  all_goals simp_all only [Observe.frame,runOp,throw,Except.toOption]; exact .nil

theorem Edge.flow (step : Edge o d p policy t m h xs u n k) (fine : Forest o d p policy u ys ok slots) :
    Flow o d p policy m h xs n k := by
  induction step generalizing ys ok slots with
  | same | fork | joined | faultLeft | faultRight => exact .nil
  | local_ raw => exact CallTree.local_ raw
  | execute _ act _ _ =>
    rw [←List.append_nil (o.operation ..)]; exact .op act .nil
  | stop raw =>
    cases fine
    rename_i a
    generalize a.stack = ks at raw
    cases ks <;> cases InstructionStep.observed raw; exact .nil
  | waiting _ _ found leaf sent => exact .wait found leaf sent .nil
  | answer _ _ found leaf sent => rw [←List.append_nil (o.answer ..)]; exact .reply found leaf sent .nil
  | left _ ih => cases fine; apply ih; assumption
  | right _ ih => cases fine; apply ih; assumption

end Vive.Core.Reference.Interleaving.CallTree
