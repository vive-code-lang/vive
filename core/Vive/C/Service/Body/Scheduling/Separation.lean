-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Inventory

/-!
# Sibling separation at a reached native state

Every live parallel split partitions the transitive writable storage
of its two sides. Inner splits are checked independently, including
splits nested in the active arm of a serial fallback.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Inventory

def Siblings (w : World) (s : Scope) (l r : Task) :=
  ∃ xs ys, side w s false l = some xs ∧ side w s true r = some ys ∧ Disjoint w xs ys

def Separated (w : World) : Task → Prop
  | .joined s l r => Separated w l ∧ Separated w r ∧ (s.parallel → Siblings w s l r)
  | _ => True

private def siblings (w : World) (s : Scope) (l r : Task) : Bool :=
  match side w s false l,side w s true r with
  | some xs,some ys => apart w xs ys
  | _,_ => false

def check (w : World) : Task → Bool
  | .joined s l r => check w l && check w r && (!s.parallel || siblings w s l r)
  | _ => true

theorem sound (ok : check w t) : Separated w t := by
  induction t with
  | joined s l r left right =>
    simp only [check,Bool.and_eq_true] at ok
    refine ⟨left ok.1.1,right ok.1.2,fun live => ?_⟩
    have yes : siblings w s l r := by simpa [live] using ok.2
    unfold siblings at yes
    split at yes <;> try contradiction
    rename_i xs ys a b
    exact ⟨xs,ys,a,b,checked yes⟩
  | _ => trivial

theorem Owns.widen (h : Owns w xs p) (sub : xs ⊆ ys) : Owns w ys p := by
  induction h with
  | root here => exact .root (sub here)
  | step _ edge found ih => exact .step ih edge found

theorem Disjoint.restrict (h : Disjoint w xs ys) (l : left ⊆ xs) (r : right ⊆ ys) :
    Disjoint w left right := fun p a b => h p (a.widen l) (b.widen r)

theorem Siblings.active (h : Siblings w s l r) : Disjoint w (task l) (task r) := by
  obtain ⟨xs,ys,a,b,sep⟩ := h
  exact sep.restrict (subset a) (subset b)

/-- Invocations and parked callers within either side of a split. -/
def frames (t : Thread) := t.frame :: t.callers.map (·.frame)

def live : Task → List Frame
  | .active t _ | .part t _ | .blocked t _ _ => frames t
  | .joined s l r => frames s.parent ++ live l ++ live r
  | _ => []

theorem in_thread (h : f ∈ frames t) : frame f ⊆ thread t := by
  intro i mem
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_append_left _ mem
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,hk,mem⟩)

theorem in_task (h : f ∈ live t) : frame f ⊆ task t := by
  induction t with
  | joined s l r left right =>
    simp only [live,List.mem_append] at h
    intro i at_
    simp only [task,List.mem_append]
    rcases h with ((local_ | earlier) | later)
    · exact Or.inl (Or.inl (Or.inl (in_thread local_ at_)))
    · exact Or.inl (Or.inr (left earlier at_))
    · exact Or.inr (right later at_)
  | active | part | blocked => exact in_thread h
  | _ => contradiction

theorem Siblings.frames (h : Siblings w s l r) (a : f ∈ live l) (b : g ∈ live r) :
    Disjoint w (frame f) (frame g) := h.active.restrict (in_task a) (in_task b)

/-- References into sibling activations designate distinct physical objects,
    even when each reference independently carries a lifetime and offset. -/
theorem Siblings.references (h : Siblings w s l r) (a : f ∈ live l) (b : g ∈ live r)
    (one : f.at? i = some x) (two : g.at? j = some y)
    (left : physical x.addr.base = some p) (right : physical y.addr.base = some q) : p ≠ q := by
  intro eq
  subst q
  exact h.frames a b p (.root (indirect one left)) (.root (indirect two right))

theorem Siblings.banks (h : Siblings w s l r) (a : f ∈ live l) (b : g ∈ live r)
    (one : i ∈ f.banks) (two : j ∈ g.banks)
    (left : w.rows[i]? = some first) (right : w.rows[j]? = some second) :
    i ≠ j ∧ first.bank ≠ second.bank :=
  (h.frames a b).banks (.root (bank one)) (.root (bank two)) left right

end Inventory

end Vive.C.Service.Body.Scheduling
