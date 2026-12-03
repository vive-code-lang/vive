-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Differences
import Vive.Compiler.Optimization.Banks.Frames
import Vive.Compiler.Optimization.Banks.Sweep

/-! A projected slot contributes its exact release effect, including
during scheduled cleanup in declaration order. A clear exposes the
slot to all subsequent comparisons. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference Visibility Banks
variable {m : Hidden} {s t : Slots} {i : Nat}

theorem unmasked (eq : Agree [] s t) : s = t := by
  apply Array.ext_getElem?
  intro j
  simpa [Agree,Hidden.view,Visibility.project,Hidden.visible] using congrArg (fun slots : Slots => slots[j]?) eq

theorem slot (eq : Agree m s t) (ok : m.visible i) : s[i]! = t[i]! := by
  simp only [CallInventory.value_eq_join]
  have at_ := congrArg (fun slots : Slots => slots[i]?) eq
  simp only [Hidden.view,Visibility.get ok] at at_
  rw [at_]

theorem args (eq : Agree m s t) (ok : ∀ i ∈ xs, m.visible i) : actuals s xs = actuals t xs := by
  unfold actuals
  congr 1
  apply List.map_congr_left
  exact fun i h => slot eq (ok i h)

private theorem projected : dispose (m.view s)[i]! mem = dispose s[i]! mem := by
  simp only [CallInventory.value_eq_join,Hidden.view,Visibility.project,Array.getElem?_mapIdx]
  cases s[i]? with
  | none => rfl
  | some value =>
    cases visible : m.visible i <;> try rfl
    cases value with
    | none => rfl
    | some v =>
      change dispose (Hidden.forget v) mem = release v mem
      unfold Hidden.forget
      split
      · rename_i h
        rw [h]; rfl
      · rfl

theorem releases (eq : Agree m s t) : dispose s[i]! mem = dispose t[i]! mem := by
  rw [←projected (m := m) (s := s),←projected (m := m) (s := t),eq]

theorem installed (eq : Agree m s t) : Agree m (s.set! i u) (t.set! i u) := by
  apply (eq.set i u).widen
  exact List.all_eq_true.mpr (fun _ hit => List.contains_iff_mem.mpr (List.mem_filter.mp hit).1)

def expose (mask : Hidden) (slot : Banks.Stamp) :=
  let (i,ty,kept) := slot
  if kept then mask else if ty == Ty.word || ty == Ty.owner then mask.reveal i else mask

open Correspondence.Scheduling (bankLayout)
def swept (d : Proc) (m : Hidden) := (bankLayout d).foldl expose m

def Updated (mask : Hidden) (s t : Swept) :=
  s.rows = t.rows ∧ s.memory = t.memory ∧ Agree mask s.slots t.slots

private theorem transition (u : Stamp) (prev : Updated m x y) :
    Updated (expose m u) (flush keys_ x u) (flush keys_ y u) := by
  obtain ⟨rows,mem,values⟩ := prev
  rcases u with ⟨i,ty,kept⟩
  simp only [expose,flush]
  split
  · exact ⟨by rw [rows],mem,values⟩
  · split
    · exact ⟨rows,by rw [mem]; exact releases values,values.clear i⟩
    · exact ⟨rows,mem,values⟩

private theorem loop (xs : List Stamp) (current : Updated m x y) :
    Updated (xs.foldl expose m) (xs.foldl (flush keys_) x) (xs.foldl (flush keys_) y) := by
  induction xs generalizing m x y with
  | nil => exact current
  | cons h _ ih => exact ih (transition h current)

theorem cleanup (eq : Agree m s t) (rows : keys ls = keys rs) (labels : bankLayout a = bankLayout b) :
    Updated (swept b m) (cleaned a s mem (keys ls)) (cleaned b t mem (keys rs)) := by
  simp only [cleaned,labels,rows]
  exact loop _ ⟨rfl,rfl,eq⟩

end Vive.Compiler.Optimization.Scheduled
