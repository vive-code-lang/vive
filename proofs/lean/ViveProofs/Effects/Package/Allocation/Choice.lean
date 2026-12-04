-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Slots
import ViveProofs.Cost.Naming.Search
import Vive.Core.Result

/-! When the preferred label is occupied, the numbered search
    terminates at the first free spelling. Primary labels are reserved
    until the source parameter itself claims them. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.NameSupply (first candidate)
open ViveProofs.Cost.Naming (Search Supply finite)

def Reserved (w : Labels) (k : String) := w[k]? = some .reserved
def Issued (w : Labels) (k : String) := w[k]? = some .assigned

def Preferred (w : Labels) (n : String) (head : Bool) := w[n]? = none ∨ (Reserved w n ∧ head)

theorem fallback (w : Labels) (stem : String) : ∃ k, Search w.contains stem 1 k ∧
    first w.contains stem 1 = (k,candidate stem k) ∧ w[candidate stem k]? = none ∧ k ≤ 1+w.size := by
  have supply : Supply w.contains stem 1 w.keys := by
    intro k _ mem
    exact Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_contains.mpr mem)
  obtain ⟨k,h,limit⟩ := finite supply
  refine ⟨k,h,h.result,?_,by simpa using limit⟩
  apply Std.HashMap.getElem?_eq_none
  simp only [Std.HashMap.mem_iff_contains,h.fresh,Bool.false_eq_true,not_false_eq_true]

theorem prefer (h : Preferred w n head) : choose w n head = n := by
  rcases h with empty | ⟨taken,on⟩
  · rw [choose,empty]
  · unfold Reserved at taken
    simp [choose,taken,on]

theorem occupied (h : ¬Preferred w n head) :
    choose w n head = (first w.contains (n ++ "_") 1).2 := by
  unfold choose
  cases eq : w[n]? with
  | none => exact (h (.inl eq)).elim
  | some why =>
    cases why with
    | assigned => rfl
    | reserved =>
      have no : ¬head := fun t => h (.inr ⟨eq,t⟩)
      simp [no];rfl

theorem choose_free (w : Labels) (n) (head) : ¬Issued w (choose w n head) := by
  classical
  by_cases permitted : Preferred w n head
  · rw [prefer permitted]
    rcases permitted with empty|⟨reserved,_⟩
    · simp [Issued,empty]
    · unfold Reserved at reserved
      simp [Issued,reserved]
  obtain ⟨_,_,result,miss,_⟩ := fallback w (n ++ "_")
  simp [occupied permitted,Issued,result,miss]

theorem preserves {primary : Bool} (held : Reserved w k) (separate : primary → k ≠ name) : k ≠ choose w name primary := by
  classical
  by_cases permitted : Preferred w name primary
  · rw [prefer permitted]
    rcases permitted with empty|⟨_,head⟩
    · rintro rfl
      simp [Reserved,empty] at held
    · exact separate head
  obtain ⟨_,_,search,free,_⟩ := fallback w (name ++ "_")
  rw [occupied permitted,search]
  intro eq
  unfold Reserved at held
  rw [eq,free] at held
  cases held

end ViveProofs.Effects.Package.Allocation
