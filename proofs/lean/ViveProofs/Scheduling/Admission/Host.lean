-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Fork
import Vive.Core.Reference.Interleaving.Host
import Vive.Core.Reference.Provider.Request

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Interleaving
open Scheduler (Activation)

def Closed (p : Checked) := p.procs.all (·.decl.nativeLeaf.isNone)

private theorem local_ (ok : Closed p) (found : Machine.findProc p name = .ok q)
    (native : q.decl.nativeLeaf = some leaf) : False := by
  have member := List.mem_of_find?_eq_some (Interleaving.procedure found)
  have h := List.all_eq_true.mp ok q member
  simp [native] at h

private theorem lacks {f : Machine.Frame} (no : Provider.Replay.request? p f = none)
    (site : f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n))
    (prep : prepareCall f.slots args ws = .ok (some (actual,parents)))
    (found : Machine.findProc p name = .ok q) (native : q.decl.nativeLeaf = some leaf) : False := by
  let call := Provider.Replay.Request.mk _ _ _ _ _ _ _ _ _ _ site prep found native
  rw [call.selected] at no
  cases no

theorem Closed.absent {f : Machine.Frame} (closed : Closed p) : Provider.Replay.request? p f = none := by
  cases Provider.Replay.request? p f
  · rfl
  rename_i call
  exact (local_ closed call.found call.native).elim

def attach (h : σ) (r : Scheduler.Task × Scheduler.World) := (r.1,r.2,h)

private theorem advance {a : Activation} (ok : Provider.Replay.request? p a.frame = none) : Hosted.advance driver p cfg policy a (w,h) =
    (Scheduler.active p cfg policy a w).map (attach h) := by
  unfold Hosted.advance Hosted.observe
  dsimp only
  split
  · rename_i t v actual
    change Except.ok (t,v,h) = _
    rw [actual]; rfl
  · rename_i _ actual
    rw [actual]
    repeat' first | rfl | exact (lacks ok (by assumption) (by assumption) (by assumption) (by assumption)).elim | split

theorem select_empty {a : Activation} (ok : Provider.Replay.request? p a.frame = none) : Hosted.select driver p cfg policy vote a (w,h) =
    (Scheduler.active p cfg (adjust policy a (vote a)) a w).map (attach h) := by
  unfold adjust
  change (if gate a && !mandatory a && !vote a then _ else _) = _
  by_cases sel : (gate a && !mandatory a && !vote a) = true
  · simp only [sel,↓reduceIte]
    rfl
  · simp only [sel,↓reduceIte]
    exact advance ok

theorem select (ok : Closed p) : Hosted.select driver p cfg policy vote a (w,h) =
    (Scheduler.active p cfg (adjust policy a (vote a)) a w).map (attach h) := select_empty (Closed.absent ok)

def issued : Scheduler.Task → Bool
  | .joining .. => true
  | _ => false

theorem atGate (here : gate a)
    (run : Scheduler.active p cfg (adjust policy a choice) a w = .ok (t,v)) :
    issued t = launch policy a choice := by
  obtain ⟨_,_,hit⟩ := instruction here
  simp only [Scheduler.active,Interleaving.hit hit,decision policy choice here] at run
  cases yes : launch policy a choice
  · simp [yes,pure,Except.pure] at run
    rw [←run.1]; rfl
  · simp only [yes,Bool.not_true,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at run
    repeat' first | contradiction | (cases run <;> rfl) | split at run

end ViveProofs.Scheduling.Admission
