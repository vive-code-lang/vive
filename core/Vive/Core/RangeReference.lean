-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Range.Restoration
import Vive.Core.Reference.Primitive.Frame
import Vive.Core.WrittenSlots

/-! A known write footprint covers every slot changed by a reference operation. -/
namespace Vive.Core.Range
open Reference

/-- A frame update may change only the listed slots. -/
private def Covers (s : Slots) (written : List Nat) (t : Slots) :=
  ∀ i, i ∉ written → t[i]? = s[i]?

private theorem Covers.self : Covers s written s := fun _ _ => rfl

private theorem Covers.set (inside : d ∈ written) (h : Covers s written t) :
    Covers s written (t.set! d v) := by
  intro i outside
  have ne : d ≠ i := fun eq => outside (eq ▸ inside)
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne ne, h i outside]

private theorem ensured_writes {step : Result Reference.Effect} (ran : step = .ok out)
    (known : writtenSlots out.ok op = some written)
    (stable : Result.Ensures (fun y => ∀ ds, writtenSlots y.ok op = some ds → Covers s ds y.slots) step) :
    Covers s written out.slots := by
  unfold Result.Ensures at stable
  exact stable out ran written known

/-- The listed writes cover the real reference update, including occupancy.
    On a modeled refusal, the list may be smaller than on success. -/
theorem reference_writes {s : Slots} (raw : runOp policy s m op = .ok out)
    (known : writtenSlots out.ok op = some changed) :
    ∀ i, i ∉ changed → out.slots[i]? = s[i]? := by
  cases op <;> try contradiction
  case object op =>
    cases known
    intro i outside
    exact Reference.object_frame raw (by simpa using outside)
  case host h =>
    cases known
    rcases (Reference.host_frame raw).2 with same | ⟨d,v,dest,changed⟩
    · rw [same]; exact fun _ _ => rfl
    · rw [dest,changed]; exact set_other d (some v)
  case alloc d size =>
    cases known
    obtain ⟨_,_,h⟩ := Reference.alloc_frame raw
    rcases h with ⟨_,same⟩ | ⟨_,_,same⟩
    · rw [same]; exact fun _ _ => rfl
    · rw [same]; exact set_other d _
  case fromWords d items =>
    cases known
    rcases Reference.from_words_frame raw with same | ⟨_,same⟩
    · rw [same]; exact fun _ _ => rfl
    · rw [same]; exact set_other d _
  case endLoans fields =>
    cases raw; cases known
    exact moved_other s _
  case caseOf src tag fields borrowed =>
    obtain ⟨⟨active,payload⟩,_,raw⟩ := Result.bind_ok raw
    dsimp only at raw
    split at raw <;> cases raw <;> cases known
    · exact fun _ _ => rfl
    · intro i outside
      cases borrowed <;> simp only [Bool.false_eq_true,if_false,if_true,List.mem_cons,not_or] at outside ⊢
      · rw [assigned_other, set_other src none i (by simpa using outside.1)]
        exact fun pair member equal => outside.2 (equal ▸ (List.of_mem_zip member).1)
      · apply assigned_other s (fields.zip payload) (fun v => some (.reference v))
        exact fun pair member equal => outside (equal ▸ (List.of_mem_zip member).1)
  case pack dst fields | inject dst _ fields =>
    obtain ⟨values,_,done⟩ := Result.bind_ok raw
    cases done; cases known
    intro i outside
    simp only [List.mem_cons,not_or] at outside
    rw [set_other dst _ i (by simpa using outside.1)]
    exact moved_other s _ i outside.2
  case unpack src fields =>
    obtain ⟨value,_,done⟩ := Result.bind_ok raw
    cases value <;> try contradiction
    case record vs =>
      cases done; cases known
      intro i outside
      simp only [List.mem_cons,not_or] at outside
      rw [assigned_other, set_other src none i (by simpa using outside.1)]
      intro pair member equal
      obtain ⟨field,v⟩ := pair
      exact outside.2 (equal ▸ (List.of_mem_zip member).1)
  -- The remaining operations update statically listed slots on each edge.
  -- Compose those updates through the operation's successful reads.
  case' destination op => cases op
  case' openWindow window => cases window
  all_goals
    apply ensured_writes raw known
    simp only [runOp, projectWindow, writtenSlots, destinationWrites, Reference.destinationOp, Option.some.injEq, forall_eq']
    repeat' first
      | simp only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw,
          if_true, if_false, List.mem_cons, true_or, or_true, Covers.self, Covers.set]
      | intro _
      | split

/-- Excluding a slot from the success footprint preserves its full contents
    and occupancy on either edge of a reference operation. -/
theorem preservesSlot_sound (ran : runOp policy s m op = .ok out) (kept : preservesSlot i op = true) :
    out.slots[i]? = s[i]? := by
  obtain ⟨_,known,away⟩ := preservesSlot_on_edge kept out.ok
  exact reference_writes ran known i away

end Vive.Core.Range
