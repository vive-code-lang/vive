-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement
import Vive.Core.Check.Flow.Edits

/-! Each accepted transfer of loan parents agrees with the corresponding
    update of the declarative frame. -/
namespace Vive.Core.Check.Flow.Retirement

variable {f : Live} {i : Nat} {ends : List Nat}

abbrev Edit := WindowEdit
def image (v : Edit f) := (v.getD ⟨f,rfl⟩).val

abbrev Productive := WindowOrigins.Relocatable

private theorem written (ed : Edit f)
    (valid : Active f ends i → WindowOrigins.checkedSources types scheduled f ends i ≠ []) :
    image (rebaseWindow types scheduled f ends ed i) = Typing.writeWindow f ends (image ed) i := by
  by_cases on : WindowOrigins.active f ends i
  · have nonempty := valid on
    have same := WindowOrigins.checked_eq nonempty
    rw [same] at nonempty
    cases found : WindowOrigins.sources f ends i with
    | nil => contradiction
    | cons j js =>
      simp [image,rebaseWindow,Typing.writeWindow,WindowOrigins.update,on,same,found,WindowOrigins.state,
        Array.set!_eq_setIfInBounds]
  simp [rebaseWindow,Typing.writeWindow,WindowOrigins.update,on]

private theorem swept (xs : List Nat) (a : Edit f) (valid : Productive types scheduled f ends xs) :
    image (xs.foldl (rebaseWindow types scheduled f ends) a) = xs.foldl (Typing.writeWindow f ends) (image a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,←written a (valid x List.mem_cons_self)]
    exact ih _ (fun j mem => valid _ (.tail _ mem))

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
  dsimp only
  split
  · rename_i no
    simp [Active,WindowOrigins.active,List.isEmpty_iff.mp no] at on
  exact seen xs none on vacant rfl (.inl member)

theorem agree (g : Typing.Env) (f : Live) (op : Op)
    (valid : Productive g.slots (Typing.scheduled op) f (Typing.endingSlots op) (Typing.returnedWindows g)) :
    image (retireWindows g.slots (Typing.returnedWindows g) f op) = Typing.retire g f op := by
  by_cases no : (Typing.endingSlots op).isEmpty
  · simp [retireWindows,Typing.retire,no,image]
  by_cases none_ : (Typing.returnedWindows g).isEmpty
  · simp [retireWindows,Typing.retire,List.isEmpty_iff.mp none_,image]
  simp only [retireWindows,Typing.retire,no,none_,Bool.false_eq_true,if_false]
  exact swept _ none valid

end Vive.Core.Check.Flow.Retirement
