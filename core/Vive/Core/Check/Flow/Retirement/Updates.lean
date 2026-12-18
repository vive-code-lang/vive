-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement
import Vive.Core.Check.Flow.Edits

/-! The issuer writes only changed descriptors. The frame rule reinstalls
    the value at each returned slot. Their sweeps produce the same frame. -/
namespace Vive.Core.Check.Flow.Retirement

variable {f : Live} {i : Nat} {ends : List Nat}

abbrev Edit (f : Live) := Option {out : Live // out.size = f.size}
def image (v : Edit f) := (v.getD ⟨f,rfl⟩).val

private def keep (f : Live) (ends : List Nat) (out : Live) := ∀ i, Active f ends i = false → out[i]! = f[i]!

private def install (f : Live) (ends : List Nat) (out : Live) (i : Nat) :=
  out.setIfInBounds i (Typing.promote f ends i)

private theorem reinstall (s : Live) (i : Nat) : s.setIfInBounds i s[i]! = s := by
  by_cases h : i < s.size
  · simp [Array.setIfInBounds,h,getElem!_pos s i h]
  simp [Array.setIfInBounds,h]

private theorem unchanged (initial : keep f ends now) (off : Active f ends i = false) : install f ends now i = now := by
  rw [install,inactive off,←initial _ off,reinstall]

private theorem preserve (initial : keep f ends now) : keep f ends (install f ends now i) := by
  intro j inactive_
  by_cases same : i = j
  · cases same; rw [unchanged initial inactive_]; exact initial _ inactive_
  unfold install
  rw [←Array.set!_eq_setIfInBounds,set_cell,if_neg (fun h => same h.1)]
  exact initial _ inactive_

abbrev Productive := WindowOrigins.Relocatable

private theorem written (ed : Edit f) (before : keep f ends (image ed))
    (valid : Active f ends i → WindowOrigins.checkedSources types scheduled f ends i ≠ []) :
    image (rebaseWindow types scheduled f ends ed i) = install f ends (image ed) i := by
  unfold rebaseWindow
  split
  · rename_i yes
    specialize valid yes
    unfold image
    dsimp only [Option.getD]
    have same := WindowOrigins.checked_eq valid
    rw [same] at valid ⊢
    cases found : WindowOrigins.sources f ends i with
    | nil => contradiction
    | cons j js =>
      simp [image,install,Typing.promote,WindowOrigins.update,yes,found,WindowOrigins.state,
        Array.set!_eq_setIfInBounds]
  rename_i off
  exact (unchanged before (Bool.eq_false_iff.mpr off)).symm

private theorem swept (xs : List Nat) (a : Edit f) (init : keep f ends (image a)) (valid : Productive types scheduled f ends xs) :
    image (xs.foldl (rebaseWindow types scheduled f ends) a) = xs.foldl (install f ends) (image a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have head := written a init (valid x List.mem_cons_self)
    rw [List.foldl_cons,List.foldl_cons,←head]
    exact ih _ (head ▸ preserve init) (fun j mem => valid _ (.tail _ mem))

private theorem empty (xs : List Nat) : xs.foldl (install f []) f = f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have off : Active f [] i = false := by simp [Active,WindowOrigins.active]
    rw [List.foldl_cons,unchanged (fun _ _ => rfl) off,ih]

theorem logical (g : Typing.Env) (f : Live) (op : Op) :
    Typing.retire g f op = (Typing.returnedWindows g).foldl (install f (Typing.endingSlots op)) f := by
  unfold Typing.retire
  dsimp only
  split
  · rename_i none_
    rw [List.isEmpty_iff.mp none_,empty]
  rfl

private theorem no_end {op : Op} (group : ∀ ids, op ≠ .endLoans ids) (drop : ∀ i, op ≠ .drop i) :
    Typing.endingSlots op = [] := by
  cases op <;> first | rfl | exact (group _ rfl).elim | exact (drop _ rfl).elim

private theorem old_slot (vacant : WindowOrigins.checkedSources types scheduled f ends i = []) (old : (image ed)[i]! = f[i]!) :
    (image (rebaseWindow types scheduled f ends ed j))[i]! = f[i]! := by
  unfold rebaseWindow
  split <;> try exact old
  change ((image ed).set! j (match WindowOrigins.checkedSources types scheduled f ends j with
    | [] => f[j]!
    | x :: xs => SlotState.fromOrigins x xs))[i]! = _
  rw [set_cell]
  by_cases here : j = i ∧ j < (image ed).size
  · rw [if_pos here,here.1,vacant]
  rw [if_neg here]
  exact old

private theorem seen (xs : List Nat) (ed : Edit f) (on : Active f ends i) (vacant : WindowOrigins.checkedSources types scheduled f ends i = [])
    (old : (image ed)[i]! = f[i]!) (included : i ∈ xs ∨ ed.isSome) :
    ∃ s, xs.foldl (rebaseWindow types scheduled f ends) ed = some s ∧ s.val[i]! = f[i]! := by
  induction xs generalizing ed with
  | nil =>
    obtain ⟨s,rfl⟩ := Option.isSome_iff_exists.mp (included.resolve_left (by simp))
    exact ⟨s,rfl,old⟩
  | cons j xs ih =>
    apply ih _ (old_slot vacant old)
    rcases included with member | marked
    · rcases List.mem_cons.mp member with rfl | member
      · right
        simp [rebaseWindow,show WindowOrigins.active f ends i from on]
      exact .inl member
    right
    unfold rebaseWindow
    split <;> first | rfl | exact marked

theorem orphan {xs : List Nat} (member : i ∈ xs) (on : Active f (Typing.endingSlots op) i)
    (vacant : WindowOrigins.checkedSources types (Typing.scheduled op) f (Typing.endingSlots op) i = []) :
    ∃ s, retireWindows types xs f op = some s ∧ s.val[i]! = f[i]! := by
  unfold retireWindows
  split
  · rename_i absent
    rw [List.isEmpty_iff.mp absent] at member
    contradiction
  split
  all_goals first
    | exact seen xs none on vacant rfl (.inl member)
    | rw [no_end (by assumption) (by assumption)] at on; simp [Active,WindowOrigins.active] at on

theorem agree (g : Typing.Env) (f : Live) (op : Op)
    (valid : Productive g.slots (Typing.scheduled op) f (Typing.endingSlots op) (Typing.returnedWindows g)) :
    image (retireWindows g.slots (Typing.returnedWindows g) f op) = Typing.retire g f op := by
  rw [logical]
  unfold retireWindows
  split
  · rename_i nobody
    rw [List.isEmpty_iff.mp nobody]; rfl
  split
  all_goals first
    | exact swept _ none (fun _ _ => rfl) valid
    | rw [no_end (by assumption) (by assumption),empty]; rfl

end Vive.Core.Check.Flow.Retirement
