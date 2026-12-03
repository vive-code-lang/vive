-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Selection
import Vive.Core.Reference.Interleaving.CallTree.Replay

/-! Follow a particular instruction in a projected invocation.
    The inversion recovers the memory sampled at an observed
    operation, or the two separate histories of a local call. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

variable {f : Frame} {op : Op}

def dataOnly : Op → Bool
  | .call .. | .joinStart => false
  | _ => true

theorem Eval.effect (here : f.proc.code[f.pc]? = some (.step op y n)) (data : dataOnly op)
    (path : Eval o d p policy f log tag slots) :
    ∃ m out xs, Change policy f.proc.decl f.slots m op out ∧ log = o.operation op f.slots m out ++ xs ∧
      Eval o d p policy (next f y n out.ok out.slots) xs tag slots := by
  cases path with
  | op site change_ rest =>
    rw [hit here] at site
    cases site
    exact ⟨_,_,_,change_,rfl,rest⟩
  | fork site _ _ _ _ _ _ => obtain ⟨_,_,gate⟩ := fork_at site; cases here.symm.trans gate; cases data
  | ret site | jump site _ => cases here.symm.trans site
  | refused site _ _ | call site _ _ _ _ _ | foreign site _ _ _ _ _ => cases here.symm.trans site; cases data

theorem Eval.after (here : f.proc.code[f.pc]? = some (.step op y n)) (data : portable op) (silent : Quiet o)
    (run : runOp policy f.slots m op = .ok out) (path : Eval o d p policy f log tag slots) :
    Eval o d p policy (next f y n out.ok out.slots) log tag slots := by
  have regular : dataOnly op := by cases op <;> first | rfl | contradiction
  obtain ⟨base,eff,xs,move,rfl,tail⟩ := path.effect here regular
  have same := Except.ok.inj ((move.portable data).symm.trans run)
  rw [silent _ _ _ _ data,List.nil_append,←same]
  exact tail

theorem Eval.goto (here : f.proc.code[f.pc]? = some (.jump y)) (path : Eval o d p policy f log tag slots) :
    Eval o d p policy {f with pc := y} log tag slots := by
  cases path with
  | jump site tail => cases here.symm.trans site; exact tail
  | op site _ _ => rw [hit here] at site; cases site
  | fork site _ _ _ _ _ _ => obtain ⟨_,_,gate⟩ := fork_at site; cases here.symm.trans gate
  | ret site | refused site _ _ | call site _ _ _ _ _ | foreign site _ _ _ _ _ => cases here.symm.trans site

theorem Eval.finished (here : f.proc.code[f.pc]? = some (.ret ok)) (path : Eval o d p policy f log tag slots) :
    log = [] ∧ tag = ok ∧ slots = f.slots := by
  cases path with
  | ret site => cases here.symm.trans site; exact ⟨rfl,rfl,rfl⟩
  | op site _ _ => rw [hit here] at site; cases site
  | fork site _ _ _ _ _ _ => obtain ⟨_,_,gate⟩ := fork_at site; cases here.symm.trans gate
  | jump site _ | refused site _ _ | call site _ _ _ _ _ | foreign site _ _ _ _ _ => cases here.symm.trans site

theorem Change.call_impossible (h : Change policy decl slots m (.call name ts args ws) out) : False := by
  cases h with
  | value bad => cases bad
  | denied bad => cases bad
  | scheduled bad _ => cases bad

theorem Eval.invoked (here : f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n))
    (prep : prepareCall f.slots args ws = .ok (some (values,parents)))
    (located : Machine.findProc p name = .ok q) (ordinary : q.decl.nativeLeaf = none)
    (path : Eval o d p policy f log tag slots) :
    ∃ xs ys ok out, log = xs ++ ys ∧ Eval o d p policy (Machine.frame q values) xs ok out ∧
      Eval o d p policy (resume f args parents y n ok out) ys tag slots := by
  cases path with
  | call site prepared found _ called tail =>
    cases here.symm.trans site
    cases prep.symm.trans prepared
    cases located.symm.trans found
    exact ⟨_,_,_,_,rfl,called,tail⟩
  | op site act _ => rw [hit here] at site; cases site; exact act.call_impossible.elim
  | fork site _ _ _ _ _ _ => obtain ⟨_,_,gate⟩ := fork_at site; cases here.symm.trans gate
  | refused site bad _ => cases here.symm.trans site; cases prep.symm.trans bad
  | foreign site _ found native _ _ => cases here.symm.trans site; cases located.symm.trans found; cases ordinary.symm.trans native
  | ret site | jump site _ => cases here.symm.trans site

theorem Change.destination (h : Change policy decl s m (.destination dest) out) :
    runOp policy s m (.destination dest) = .ok out := by
  cases h with
  | value raw => exact raw
  | denied bad => cases bad
  | scheduled bad _ => cases bad

end Vive.Core.Reference.Interleaving.CallTree
