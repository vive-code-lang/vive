import Vive.Values.Reference.Operations

namespace Vive.Std.BTreeReplace
open Vive.Values Vive.Values.Reference

/-- `slots.take` leaves a vacant cell at the exact index it transfers. Packing
    the candidate with the old value does not alter this table. `slots.put`
    therefore succeeds at that index and regains the original live count. -/
theorem restore_after_take {cells : Array (Option Value)}
    (inside : i.toNat < cells.size)
    (table : readIndexed s arr = .ok (n, cells.setIfInBounds i.toNat none))
    (index : readArg s idx = .ok i) (item : liveAt s elem = .ok pair) :
    runOp policy s mem (.sput arr idx elem) =
      .ok ⟨true, (s.set! elem none).set! arr (some (.indexed (n+1)
        ((cells.setIfInBounds i.toNat none).setIfInBounds i.toNat (some pair)))), mem⟩ := by
  have vacant := @Array.getElem?_setIfInBounds_self_of_lt (Option Value) cells i.toNat none inside
  simp [runOp, table, index, item, vacant, bind, Except.bind, pure, Except.pure]

/-- Every search key in the occupied table has the same priority after
    replacing the one resident with an equal-priority candidate. -/
theorem priorities_unchanged {cells : Array (Option K)} {priority : K → P}
    (inside : i < cells.size) (resident : cells[i]? = some (some old))
    (equal : priority new = priority old) :
    (((cells.setIfInBounds i none).setIfInBounds i (some new)).map (Option.map priority)) =
      cells.map (Option.map priority) := by
  apply Array.ext_getElem?
  intro j
  by_cases same : i = j
  · subst j
    have at_i : cells[i] = some old := by
      simpa [Array.getElem?_eq_getElem inside] using resident
    simp [Array.getElem?_map, Array.getElem?_setIfInBounds, inside, at_i, equal]
  · simp [Array.getElem?_map, Array.getElem?_setIfInBounds, same]

end Vive.Std.BTreeReplace
