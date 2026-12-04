-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Note

/-! The chronological atomic journal of any completed hosted run. Each entry is a defined C request paired with its actual reply and specifies the exact next physical table. Waiting and shared-cell interactions preserve the atomic table. -/
namespace Vive.C.Sync.Scheduled

open Core.Reference.Interleaving.CallTree (Flow)
open Runtime (State Installed driver)
open Atomic (Heap)
variable {s : Installed text}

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
