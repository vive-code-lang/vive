-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Visibility
import Vive.Core.Reference.Preparation

/-! Projecting a caller preserves the complete call preflight and the
parked arguments. Restoration uses only the callee's formal positions. -/

namespace Vive.Core.Reference.Visibility

variable {edit : Value → Option Value}

theorem slot (h : m i = true) : (project m edit s)[i]! = s[i]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, get h]

theorem call (h : exposed m (.call name types args ws)) :
    prepareCall (project m edit s) args ws = prepareCall s args ws := by
  simp only [exposed, Bool.and_eq_true, List.all_eq_true] at h
  apply prepare_same (fun i hi => slot (h.1 i hi))
  · intro w hw
    simp only [readByteView, live (h.2 w hw).1.1]
  · apply List.map_congr_left
    intro w hw
    simp only [windowRead, word (h.2 w hw).1.2, word (h.2 w hw).2]

theorem move : project m edit (moveArgs s args) = moveArgs (project m edit s) args :=
  clear_many _

def PrefixEqual (n : Nat) (s t : Slots) : Prop := ∀ i, i < n → s[i]! = t[i]!

theorem PrefixEqual.parents (slots : PrefixEqual n s t) (eq : s.size = t.size)
    (parents : List (Nat × ByteView)) :
    PrefixEqual n (restoreParents parents s) (restoreParents parents t) := by
  induction parents generalizing s t with
  | nil => exact slots
  | cons parent ps ih =>
    rcases parent with ⟨index,view⟩
    apply ih (s := s.set! index (some (.byteView view))) (t := t.set! index (some (.byteView view)))
    · intro i hi
      by_cases same : index = i
      · subst i
        simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
        by_cases inside : index < t.size <;> simp [eq,inside,Array.setIfInBounds]
        simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using slots index hi
      · simpa only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_ne same] using slots i hi
    · simp [Array.set!_eq_setIfInBounds,eq]

/-- A call only observes as many returned positions as it had actuals,
even when actuals repeat or window parents must be restored. -/
theorem restore (included : ∀ i ∈ args, m i = true)
    (same : PrefixEqual args.length s t) :
    project m edit (restoreArgs saved args s) = restoreArgs (project m edit saved) args t := by
  have go (args : List Nat) (at_ : Nat) (saved : Slots)
      (included : ∀ i ∈ args, m i = true)
      (read : ∀ i, i < at_ + args.length → s[i]! = t[i]!) :
      let install := fun (r : Slots) (xs : Slots) (p : Nat × Nat) => xs.set! p.1 r[p.2]!
      project m edit ((args.zipIdx at_).foldl (install s) saved) =
        (args.zipIdx at_).foldl (install t) (project m edit saved) := by
    induction args generalizing at_ saved with
    | nil => rfl
    | cons i more ih =>
      simp only [List.zipIdx_cons, List.foldl_cons]
      have next := ih (at_+1) (saved.set! i s[at_]!) (List.forall_mem_cons.mp included).2
        (fun j h => read j (by simp; omega))
      dsimp only at next
      rw [next, write (included _ List.mem_cons_self), read at_ (by simp)]
  exact go args 0 saved included (by simpa only [Nat.zero_add] using same)

/-- Hidden positions begin as vacant private locals in a fresh activation. -/
def Private (m : Mask) (p : CheckedProc) : Prop :=
  ∀ i, m i = false →
    p.decl.args.length ≤ i ∧ p.decl.locals[i-p.decl.args.length]?.all (·.byteSource.isNone)

theorem Private.entry (local_ : Private m p) (arity : args.size = p.decl.args.length) :
    project m edit (entrySlots p args) = entrySlots p args := by
  apply Array.ext_getElem?
  intro i
  cases keep : m i
  · obtain ⟨lower,empty⟩ := local_ i keep
    have vacant := entry_vacant (proc := p) (args := args) (i := i)
      (by simpa only [arity] using lower) (by simpa only [arity] using empty)
    simp only [project,Array.getElem?_mapIdx,keep,Bool.false_eq_true,↓reduceIte]
    cases h : (entrySlots p args)[i]? <;> simp_all
  · exact get keep

theorem Private.visible (local_ : Private m p) (public_ : i < p.decl.args.length) : m i = true := by
  cases keep : m i
  · have bound := (local_ i keep).1
    omega
  · rfl

theorem Private.output (local_ : Private m p) :
    PrefixEqual p.decl.args.length s (project m edit s) :=
  fun _ hi => (slot (local_.visible hi)).symm

end Vive.Core.Reference.Visibility
