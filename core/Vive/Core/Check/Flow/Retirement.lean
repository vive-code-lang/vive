-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow
import Vive.Core.Typing.Monotone
import Vive.Core.Check.Join.Slots

/-! The slot order used by a join also orders rebased lenders.
    Bound indices suffice for the principal order after retirement. -/
namespace Vive.Core.Check.Flow.Retirement
open Typing (Env)

theorem cell (f : Live) (i : Nat) : (f[i]?.getD .vacant) = f[i]! := by
  cases h : f[i]? <;> simp [getElem!_def,h]; rfl

abbrev Active := WindowOrigins.active

theorem inactive (off : Active f ends i = false) : Typing.promote f ends i = f[i]! :=
  (Typing.inactive (Bool.eq_false_iff.mp off)).trans (cell ..)

private theorem activates (fit : Typing.Fits g a b) (on : Active a ends i) : Active b ends i := by
  obtain ⟨j,hj,stop⟩ := List.any_eq_true.mp on
  exact List.any_eq_true.mpr ⟨j,fit.widens.sub i hj,stop⟩

theorem inactive_of_fits (fit : Typing.Fits g a b) (off : Active b ends i = false) : Active a ends i = false :=
  Bool.eq_false_iff.mpr (fun h => Bool.noConfusion ((activates fit h).symm.trans off))

def Ready (g : Env) (f : Live) (op : Op) :=
  ∀ i ∈ Typing.returnedWindows g, Active f (Typing.endingSlots op) i →
    ∀ j ∈ WindowOrigins.sources f (Typing.endingSlots op) i, j < g.slots.size

theorem Ready.narrow (h : Ready g b op) (fit : Typing.Fits g a b) : Ready g a op :=
  fun i mem on j parent => h i mem (activates fit on) j (fit.widens.sources parent)

private theorem canonical {n : Nat} (s : SlotState) (bare : Typing.unprojected s) (bound : Typing.States.Bounded n s)
    (ordered : s.parents.Pairwise (· ≤ ·) ∧ s.parents.Nodup) : Typing.States.Plain n s := by
  have same : s.parents = (List.range n).filter s.parents.contains := by
    apply ordered_unique ordered.1 ((List.pairwise_le_range).filter _) ordered.2 (List.filter_sublist.nodup List.nodup_range)
    intro i
    simp only [List.mem_filter,List.mem_range,List.contains_iff_mem]
    exact ⟨fun h => ⟨bound i h,h⟩,And.right⟩
  refine ⟨Typing.States.unprojected_reader bare,?_⟩
  unfold Typing.States.collect
  rw [←same]
  unfold Typing.unprojected at bare
  split at bare <;> first | rfl | contradiction

theorem Ready.canonical (h : Ready g f op) (mem : i ∈ Typing.returnedWindows g) (on : Active f (Typing.endingSlots op) i) :
    Typing.States.Plain g.slots.size (Typing.promote f (Typing.endingSlots op) i) := by
  obtain ⟨project,parents⟩ := Typing.promoted on
  apply Retirement.canonical _ project
  · unfold Typing.States.Bounded
    rw [parents]
    exact h _ mem on
  rw [parents]
  exact WindowOrigins.arranged

end Vive.Core.Check.Flow.Retirement
