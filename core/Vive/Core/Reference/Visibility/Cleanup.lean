-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Visibility.Calls

/-! Eliminating a private write also removes the slot from fault unwinding.
The value at every hidden slot must have no release effect. -/

namespace Vive.Core.Reference.Visibility

abbrev erase (m : Mask) := project m (fun _ => none)

noncomputable def inert (v : Value) : Option Value := by
  classical
  exact if release v = id then some v else none

def Clean (m : Mask) (s : Slots) : Prop := project m inert s = s

theorem Clean.primitive (clean : Clean m s) (exposes : exposed m op)
    (ran : runOp policy s n op = .ok out) : Clean m out.slots := by
  have same := Visibility.primitive (edit := inert) (s := s) (mem := n) (policy := policy) exposes
  rw [clean, ran] at same
  exact congrArg Effect.slots (Except.ok.inj same).symm

theorem Clean.write (clean : Clean m s) (pure_ : release v = id) : Clean m (s.set! i (some v)) := by
  unfold Clean
  cases h : m i
  · rw [hidden_write h,clean]
    simp [inert,pure_]
  · rw [Visibility.write h,clean]

theorem Clean.clear (clean : Clean m s) : Clean m (s.set! i none) := by
  unfold Clean
  rw [Visibility.clear,clean]

theorem Clean.move (clean : Clean m s) (args : List Nat) : Clean m (moveArgs s args) := by
  unfold Clean
  rw [Visibility.move,clean]

theorem Clean.restore (clean : Clean m s) (visible : ∀ i ∈ args, m i = true) :
    Clean m (restoreArgs s args out) := by
  unfold Clean
  rw [Visibility.restore visible (t := out) (fun _ _ => rfl), clean]

theorem erase_write (h : m i = false) : erase m (s.set! i v) = erase m s := by
  apply Array.ext_getElem?
  intro j
  by_cases e : i = j
  · subst j
    simp only [erase,project,Array.getElem?_mapIdx,h,Bool.false_eq_true,↓reduceIte]
    by_cases inside : i < s.size <;> simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside]
  · simp only [erase,project,Array.getElem?_mapIdx,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne e]

theorem Clean.inert (clean : Clean m s) (hidden : m i = false) (slot : s[i]? = some (some v)) :
    release v = id := by
  have hit := congrArg (fun (slots : Slots) => slots[i]?) clean
  simp [project,hidden,slot,Visibility.inert] at hit
  exact hit

def dispose (v : Option Value) (mem : Memory) := v.elim mem (fun x => release x mem)

/-- Unwinding the projected frame releases exactly the same owners, in
the same order. This also holds for a caller parked across a nested call. -/
theorem project_unwind {m : Mask} {s : Slots} {edit : Value → Option Value} (safe : ∀ i v, m i = false → s[i]? = some (some v) → dispose (edit v) = release v) (mem : Memory) :
    (project m edit s).foldr dispose mem = s.foldr dispose mem := by
  have same : (project m edit s).map dispose = s.map dispose := by
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_map,erase,project,Array.getElem?_mapIdx]
    cases h : s[i]? with
    | none => rfl
    | some cell =>
      cases visible : m i with
      | true => simp [visible]
      | false =>
        cases cell with
        | none => rfl
        | some v => exact congrArg some (safe i v visible h)
  simpa only [Array.foldr_map] using
    congrArg (fun (effects : Array (Memory → Memory)) => effects.foldr (fun f v => f v) mem) same

theorem Clean.unwind (clean : Clean m s) (mem : Memory) :
    (erase m s).foldr dispose mem = s.foldr dispose mem :=
  project_unwind (edit := fun _ => none) (fun _ _ hidden slot => (clean.inert hidden slot).symm) mem

end Vive.Core.Reference.Visibility
