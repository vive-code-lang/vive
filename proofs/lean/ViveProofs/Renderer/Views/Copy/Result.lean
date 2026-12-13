-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Copy.Passage
import Vive.C.Views.Worker.Delivery

/-! Changes to the private sample and cursors preserve public arguments. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Program (Passage Saved Resolver PrefixEq leave)
variable {s : Slots} {w : Worker}

def publish (w : Worker) (s : Slots) (t : Locals) := Paint.slot (board w s t) (w.params.length-1) t.written

def origin (n : Nat) (s : Slots) : Locals := ⟨0,0,s[n+5]!,s[n+7]?.join⟩

private theorem at_word (h : readWord s i = some x) : s[i]? = some (atom x) := by
  unfold readWord at h
  split at h <;> cases h; assumption

theorem initial (rd : readWord s (n+3) = some 0) (wr : readWord s (n+4) = some 0) :
    cells n s (origin n s) = s := by
  apply Array.ext (by simp)
  intro i _ live
  simp only [cells,Array.getElem_ofFn,Locals.at,origin]
  split
  · subst i; exact (Array.getElem?_eq_some_iff.mp (at_word rd)).2.symm
  split
  · subst i; exact (Array.getElem?_eq_some_iff.mp (at_word wr)).2.symm
  split
  · subst i; exact getElem!_pos s _ live
  split
  · subst i; simp [live]
  rfl

theorem same_outputs {x y : Locals} (same : x.written = y.written) :
    PrefixEq w.params.length (publish w s x) (publish w s y) := by
  constructor
  · simp [publish,Paint.slot,board]
  · intro i low
    have e : (board w s y)[i]? = (board w s x)[i]? := by
      simp [board,before (by omega : i < w.params.length+3)]
    by_cases hit : i = w.params.length-1
    · subst i
      simp [publish,Paint.slot,board,same,Array.getElem?_setIfInBounds]
    · simp [publish,Paint.slot,Ne.symm hit,e]

end ViveProofs.Renderer.Views.ByteCopy
