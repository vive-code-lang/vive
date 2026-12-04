-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Consistent

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open ViveProofs.Concurrency.Interference (Chain Diamond Move)
open ViveProofs.Concurrency.Confluence (Job Thread)

namespace Checkpoint

/-- A predecessor of this state has exactly one successor.
    A scheduled root activation has this property when joins
    are the only source of alternative worker steps. -/
def Forced (R : α → α → Prop) (b : α) := ∀ {x y}, R x b → R x y → y = b

/-- Any possible first step fits a path of the same length
    to this point, even if its outgoing edges stay live. -/
theorem redirect (diamond : Diamond R) (forced : Forced R b) (path : Chain R x (n+1) b) (go : R x y) :
    Chain R y n b := by
  induction n generalizing x y with
  | zero =>
    cases path with
    | next first tail =>
      rw [tail.zero] at first
      rw [forced first go]
      exact .stop
  | succ n ih =>
    cases path with
    | next first tail =>
      rcases diamond first go with rfl | ⟨_,one,two⟩
      · exact tail
      · exact .next two (ih tail one)

def single : Job → Prop
  | .join .. => False
  | _ => True

theorem immediate (one : Move op i t m u z) (two : Move op j t m v h) (s : single u) : v = u ∧ h = z := by
  cases one with
  | act a => cases two with
    | act b => exact Prod.mk.inj (Except.ok.inj (b.symm.trans a))
  | collect => cases two <;> first | contradiction | exact ⟨rfl,rfl⟩
  | left | right => contradiction

theorem arrived {e : Session σ} {v : Projection σ κ ρ} (h : single b.1) : Forced (e.reduction v op) b := by
  rintro u x ⟨_,_,one⟩ ⟨_,_,two⟩
  obtain ⟨l,r⟩ := immediate one two h
  exact Prod.ext l r

end Checkpoint

end ViveProofs.Scheduling.Admission.Dynamic
