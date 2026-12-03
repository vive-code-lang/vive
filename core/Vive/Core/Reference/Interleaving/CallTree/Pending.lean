-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Evaluation

/-! Account for the part of a worker execution still to run.
    The saved call stack and each suspended join contribute
    precisely their subsequent calls and return writes. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

inductive Stack (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (policy : RunPolicy) :
    List Continuation → Bool → Slots → List α → Bool → Slots → Prop where
  | nil : Stack o d p policy [] ok slots [] ok slots
  | next (caller : Eval o d p policy (resumeCaller saved b s) xs c t)
      (tail : Stack o d p policy ks c t ys ok slots) : Stack o d p policy (saved::ks) b s (xs ++ ys) ok slots

def Pending (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (policy : RunPolicy)
    (f : Frame) (ks : List Continuation) (log : List α) (ok : Bool) (slots : Slots) :=
  ∃ xs ys tag result, Eval o d p policy f xs tag result ∧ Stack o d p policy ks tag result ys ok slots ∧ log = xs++ys

theorem Pending.root (run : Pending o d p policy f [] log ok slots) : Eval o d p policy f log ok slots := by
  obtain ⟨_,_,_,_,h,tail,rfl⟩ := run
  cases tail
  simpa using h

inductive Forest (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (policy : RunPolicy) :
    Task → List α → Bool → Slots → Prop where
  | done : Forest o d p policy (.returned (.returned ok slots) held banks) [] ok slots
  | active {a : Activation} (run : Pending o d p policy a.frame a.stack log ok slots) : Forest o d p policy (.active a) log ok slots
  | joining {a : Activation} (left : Forest o d p policy l xs first out) (right : Forest o d p policy r ys second other)
      (order : Interleave xs ys both) (rest : Pending o d p policy (merge a.frame f first out second other) a.stack zs ok slots) :
      Forest o d p policy (.joining a f cut l r) (both ++ zs) ok slots

theorem Forest.start (h : Forest o d p policy (.active a) xs ok slots) : Pending o d p policy a.frame a.stack xs ok slots := by
  cases h; assumption

theorem interleave_left (h : Interleave xs ys both) (extra : List α) : Interleave (extra ++ xs) ys (extra ++ both) := by
  induction extra with
  | nil => exact h
  | cons _ _ ih => exact .left ih

theorem interleave_right (h : Interleave xs ys both) (extra : List α) : Interleave xs (extra ++ ys) (extra ++ both) := by
  induction extra with
  | nil => exact h
  | cons _ _ ih => exact .right ih

theorem Pending.prepend (rest : Pending o d p policy t ks log ok slots)
    (next : ∀ {xs tag out}, Eval o d p policy t xs tag out → Eval o d p policy f (pre++xs) tag out) :
    Pending o d p policy f ks (pre++log) ok slots := by
  obtain ⟨_,_,_,_,h,tail,rfl⟩ := rest
  exact ⟨_,_,_,_,next h,tail,(List.append_assoc ..).symm⟩

theorem Pending.context {f : Frame} (site : f.proc.code[f.pc]? = some (.ret ok))
    (tail : Stack o d p policy ks ok f.slots log b result) :
    Pending o d p policy f ks log b result := ⟨[],log,_,_,.ret site,tail,rfl⟩

theorem Pending.call {f : Frame} (site : f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n))
    (prepared : prepareCall f.slots args ws = .ok (some (actual,parents)))
    (found : Machine.findProc p name = .ok callee) (plain : callee.decl.nativeLeaf.isNone)
    (rest : Pending o d p policy (Machine.frame callee actual) (Provider.save f args parents y n :: ks) log ok slots) :
    Pending o d p policy f ks log ok slots := by
  obtain ⟨_,_,_,_,child,tail,rfl⟩ := rest
  cases tail with
  | next caller rest => exact ⟨_,_,_,_,.call site prepared found plain child caller,rest,(List.append_assoc ..).symm⟩

end Vive.Core.Reference.Interleaving.CallTree
