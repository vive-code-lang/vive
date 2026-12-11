-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Lifetime

/-! The chronological journal of completed atomic operations. Each
entry pairs a physical request with its reply and fixes the next table. -/
namespace Vive.C.Sync.Scheduled

open Atomic (Request Reply Heap)

structure Note where
  call : Request
  reply : Reply
  deriving Repr, DecidableEq

def Step (text : String) (heap : Atomic.Heap) (n : Note) (after_ : Atomic.Heap) :=
  ∃ out, Atomic.Ready heap n.call ∧ Atomic.run text heap n.call = some out ∧ n.reply = out.reply ∧ after_ = out.heap

inductive History (text : String) : Heap → List Note → Heap → Prop where
  | nil : History text h [] h
  | step (action : Step text h note t) (tail : History text t xs k) : History text h (note::xs) k

theorem History.append (a : History t h xs m) (b : History t m ys n) : History t h (xs ++ ys) n := by
  induction a with
  | nil => exact b
  | step head _ ih => exact .step head (ih b)

theorem History.split (chain : History t h (xs++ys) k) : ∃ m, History t h xs m ∧ History t m ys k := by
  induction xs generalizing h with
  | nil => exact ⟨_,.nil,chain⟩
  | cons _ _ ih =>
    cases chain with | step head tail =>
    obtain ⟨m,first,rest⟩ := ih tail
    exact ⟨m,.step head first,rest⟩

end Vive.C.Sync.Scheduled
