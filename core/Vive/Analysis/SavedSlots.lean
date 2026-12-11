-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Analysis.SavedSlots

abbrev Slot := Nat × Nat
abbrev Slots := _root_.Std.HashSet Slot
abbrev Adjacent := _root_.Std.HashMap Slot (List Slot)

/-- May this procedure's physical row hold a nonempty saved-word stack?
    Both native entry wrappers initialize all saved pointers to null. -/
inductive Plan where
  | marked (slots : Slots)
  | all

def Plan.mayHold (plan : Plan) (proc slot : Nat) : Bool :=
  match plan with
  | .marked slots => slots.contains (proc, slot)
  | .all => true

def connect (adj : Adjacent) (a b : Slot) : Adjacent :=
  (adj.alter a (fun ns => b :: ns.getD [])).alter b (fun ns => a :: ns.getD [])

/-- A child sees the same rows while it runs and leaves them in its caller's
    slots on either return. A move exchanges entire rows, including their banks
    and saved words; the destination may itself have saved words while vacant. -/
private def visit (adj : Adjacent) : Nat → Slots → List Slot → Plan
  | _, seen, [] => .marked seen
  | 0, _, _ :: _ => .all
  | n + 1, seen, v :: rest =>
    if seen.contains v then visit adj n seen rest
    else visit adj n (seen.insert v) (adj.getD v [] ++ rest)

/-- Every seed or alias can enqueue one visit. A vertex expands only once. -/
def closure (seeds : Slots) (adj : Adjacent) : Plan :=
  let budget := adj.fold (fun n _ vs => n + vs.length) seeds.size
  visit adj budget {} seeds.toList

private def Marked (p : Plan) (v : Slot) := p.mayHold v.1 v.2 = true

private theorem marked_iff : Marked (.marked seen) v ↔ v ∈ seen := by
  cases v
  simp only [Marked, Plan.mayHold, _root_.Std.HashSet.mem_iff_contains]

private theorem visit_closed (adj : Adjacent) (fuel : Nat) (seen : Slots) (todo : List Slot)
    (expanded : ∀ v ∈ seen, ∀ w ∈ adj.getD v [], w ∈ seen ∨ w ∈ todo) :
    (∀ v, v ∈ seen ∨ v ∈ todo → Marked (visit adj fuel seen todo) v) ∧
    (∀ v, Marked (visit adj fuel seen todo) v → ∀ w ∈ adj.getD v [], Marked (visit adj fuel seen todo) w) := by
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil =>
      constructor
      · intro v h; exact marked_iff.mpr (h.elim id (by simp))
      · intro v hv w hw; exact marked_iff.mpr ((expanded v (marked_iff.mp hv) w hw).elim id (by simp))
    | cons => exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      constructor
      · intro v h; exact marked_iff.mpr (h.elim id (by simp))
      · intro v hv w hw; exact marked_iff.mpr ((expanded v (marked_iff.mp hv) w hw).elim id (by simp))
    | cons v rest =>
      rw [visit]
      split
      · rename_i known
        have popped : ∀ x, x ∈ seen ∨ x ∈ v :: rest → x ∈ seen ∨ x ∈ rest := by
          intro x h
          rcases h with h | h
          · exact .inl h
          · rcases List.mem_cons.mp h with rfl | inRest
            · exact .inl ((_root_.Std.HashSet.mem_iff_contains).mpr known)
            · exact .inr inRest
        obtain ⟨covers, closed⟩ := ih seen rest (fun x hx w hw => popped w (expanded x hx w hw))
        exact ⟨fun w hw => covers w (popped w hw), closed⟩
      · have next : ∀ x, x ∈ seen ∨ x ∈ v :: rest →
            x ∈ seen.insert v ∨ x ∈ adj.getD v [] ++ rest := by
          intro x h
          rcases h with h | h
          · exact .inl (_root_.Std.HashSet.mem_insert.mpr (.inr h))
          · rcases List.mem_cons.mp h with rfl | inRest
            · exact .inl (_root_.Std.HashSet.mem_insert_self)
            · exact .inr (List.mem_append_right _ inRest)
        have expanded' : ∀ x ∈ seen.insert v, ∀ w ∈ adj.getD x [],
            w ∈ seen.insert v ∨ w ∈ adj.getD v [] ++ rest := by
          intro x hx w hw
          rcases _root_.Std.HashSet.mem_insert.mp hx with same | already
          · have := eq_of_beq same
            subst x
            exact .inr (List.mem_append_left _ hw)
          · exact next w (expanded x already w hw)
        obtain ⟨covers, closed⟩ := ih _ _ expanded'
        exact ⟨fun w hw => covers w (next w hw), closed⟩

theorem closure_closed (seeds : Slots) (adj : Adjacent) :
    (∀ v ∈ seeds, (closure seeds adj).mayHold v.1 v.2 = true) ∧
    (∀ v, (closure seeds adj).mayHold v.1 v.2 = true →
      ∀ w ∈ adj.getD v [], (closure seeds adj).mayHold w.1 w.2 = true) := by
  obtain ⟨covers, closed⟩ := visit_closed adj
    (adj.fold (fun n _ vs => n + vs.length) seeds.size) {} seeds.toList (by simp)
  exact ⟨fun v h => covers v (.inr (_root_.Std.HashSet.mem_toList.mpr h)), closed⟩

end Vive.Analysis.SavedSlots
