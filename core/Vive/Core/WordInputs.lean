import Vive.Core.ReferenceHistory
import Vive.Core.RangeReference
import Vive.Core.WordInputs.Select

namespace Vive.Core.WordInputs
open Reference ScalarInputs

private theorem selected_keeps {proc : CheckedProc} {i : Nat} (selected : i ∈ select proc) :
    proc.code.all (keeps i) = true := by
  obtain ⟨⟨slot,j⟩,_,picked⟩ := List.mem_filterMap.mp selected
  change (if slot.live && slot.ty == .word && proc.code.all (keeps j) then some j else none) = some i at picked
  split at picked <;> rename_i eligible
  · cases Option.some.inj picked
    exact (Bool.and_eq_true_iff.mp eligible).2
  · contradiction

/-- An instruction with a known footprint outside the input keeps it,
    even if an ordinary call supplies arbitrary values on return. -/
theorem step_kept (edge : RawStep proc policy pc s dst t)
    (safe : ∀ ins, proc.code[pc]? = some ins → keeps i ins) : t[i]? = s[i]? := by
  cases edge with
  | scheduled site event =>
    have known := safe _ site
    cases event <;> contradiction
  | jump | denied | windowRefused => rfl
  | op site raw => exact Range.preservesSlot_sound raw (safe _ site)
  | call site _ returned => exact Range.call_other _ _ _ _ (by simpa [keeps,untouched] using safe _ site)

/-- A selected input retains its actual slot value and occupancy on every
    reachable reference-machine visit. A returning call may replace all
    passed slots on either edge. A selected input is outside that list. -/
theorem reference_kept (all : proc.code.all (keeps i) = true)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc s) : s[i]? = start[i]? := by
  induction trace with
  | entry => rfl
  | next _ edge prior =>
    exact (step_kept edge fun _ site => Array.all_eq_true'.mp all _ (Array.mem_of_getElem? site)).trans prior

theorem reference_slot (selected : i ∈ select proc)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc s) : s[i]? = start[i]? :=
  reference_kept (selected_keeps selected) trace

/-- An input kept by local instructions preserves the complete caller-supplied
    scalar at every visit in the callee, on either edge. -/
theorem readOnly_reference_slot (certified : readOnly proc i = true)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc s) : s[i]? = start[i]? :=
  reference_kept (Bool.and_eq_true_iff.mp certified).2 trace

/-- Two certified parameters that begin with the same input still agree at
    every reference-machine visit, including the ordinary return site. -/
theorem readOnly_pair (left : readOnly proc i = true) (right : readOnly proc j = true)
    (inputs : start[i]? = start[j]?) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc s) :
    s[i]? = s[j]? := by
  rw [readOnly_reference_slot left trace, readOnly_reference_slot right trace, inputs]

/-- On an ordinary return the machine writes the actuals back in order.
    Writing an unchanged duplicate has exactly the effect of writing it once. -/
theorem restore_pair (caller returned : Slots) (slot : Nat) (same : returned[0]! = returned[1]!) :
    restoreArgs (moveArgs caller [slot,slot]) [slot,slot] returned =
      restoreArgs (moveArgs caller [slot]) [slot] returned := by
  simp [restoreArgs, moveArgs, List.zipIdx, Array.set!_eq_setIfInBounds, same]

end Vive.Core.WordInputs
