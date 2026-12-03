-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.State
import ViveProofs.ABI.Tuple.Packet

/-! A terminating optimizer comparison preserves the observable
parameter slots. A complete packet in one return frame therefore
gives the same complete packet in the other. -/
namespace ViveProofs.ABI.Tuple
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Optimization (observed)

private theorem fromRead {i : Nat} {s : Slots} (hit : s[i]! = some v) : s[i]? = some (some v) := by
  by_cases room : i < s.size
  · rw [getElem?_pos s i room,← getElem!_pos s i room,hit]
  · rw [getElem!_neg s i room] at hit
    cases hit

theorem Complete.transfer (same : observed (n+k) (.returned ok source) = observed (n+k) (.returned ok target))
    (valid : Complete n k target) : Complete n k source ∧ values n k source = values n k target := by
  have eq := (Prod.mk.inj (Option.some.inj same)).2
  have cell (i : Nat) (inside : i < k) : source[n+i]? = target[n+i]? := by
    have get := congrArg (fun xs : List (Option Value) => xs[n+i]?) eq
    simp [inside,List.getElem_range] at get
    have atTarget := valid i inside
    have loaded : target[n+i]! = some (.word (word target (n+i))) := by simp [getElem!_def,atTarget]
    rw [← get] at loaded
    exact (fromRead loaded).trans atTarget.symm
  have equal (i : Nat) (hi : i < k) : word source (n+i) = word target (n+i) := by
    simp only [word,cell i hi]
  refine ⟨fun i h => ?_,?_⟩
  · rw [cell i h,equal i h]; exact valid i h
  · apply List.map_congr_left
    intro i h
    rw [equal i (List.mem_range.mp h)]

theorem Behavior.finite (pub_ : Behavior style dst caller n k m source r) (done : r = .returned ok fields store) :
    ∃ out, source = .ok (out,m) := by
  cases pub_ with
  | running => cases done
  | refused h | returned h _ _ => exact ⟨_,h⟩

theorem Behavior.defined (pub_ : Behavior style dst caller n k m source r) : r ≠ .undefined := by
  cases pub_ with
  | running | refused => intro h; cases h
  | returned _ _ d => cases d <;> intro h <;> cases h

theorem Behavior.rebase (pub_ : Behavior style dst caller n k m target r)
    (left : source = .ok (before,final)) (right : target = .ok (after_,final))
    (eq : observed (n+k) before = observed (n+k) after_) : Behavior style dst caller n k m source r := by
  cases pub_ with
  | running h => rw [h] at right; cases right
  | refused h =>
    cases right.symm.trans h
    cases before with
    | fault _ => cases eq
    | returned b slots =>
      cases (Prod.mk.inj (Option.some.inj eq)).1
      exact .refused left
  | returned h done wrote =>
    cases right.symm.trans h
    cases before with
    | fault _ => cases eq
    | returned b slots =>
      cases (Prod.mk.inj (Option.some.inj eq)).1
      obtain ⟨full,sent⟩ := done.transfer eq
      exact .returned left full (sent.symm ▸ wrote)

end ViveProofs.ABI.Tuple
