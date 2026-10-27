import Vive.Values.RangeReference
import Vive.Values.ScalarInputs

namespace Vive.Values.WordInputs
open Reference ScalarInputs

def select (proc : CheckedProc) : List Nat :=
  proc.decl.args.zipIdx.filterMap fun (s,i) =>
    if s.live && s.ty == .word && proc.code.all (keeps i) then some i else none

private theorem selected_keeps {proc : CheckedProc} {i : Nat} (selected : i ∈ select proc) :
    proc.code.all (keeps i) = true := by
  obtain ⟨⟨slot,j⟩,_,picked⟩ := List.mem_filterMap.mp selected
  change (if slot.live && slot.ty == .word && proc.code.all (keeps j) then some j else none) = some i at picked
  split at picked <;> rename_i eligible
  · cases Option.some.inj picked
    exact (Bool.and_eq_true_iff.mp eligible).2
  · contradiction

private theorem kept_at {proc : CheckedProc} {i pc yes no : Nat} {op : Op}
    (all : proc.code.all (keeps i) = true) (atPC : proc.code[pc]? = some (.step op yes no)) :
    untouched i op = true := by
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
  simpa [same,keeps] using (Array.all_eq_true.mp all) pc bound

theorem untouched_on_edge {op : Op} {i : Nat} (kept : untouched i op = true) (ok : Bool) :
    ∃ changed, Range.writtenSlots ok op = some changed ∧ i ∉ changed := by
  cases op <;> cases ok <;> simp_all [untouched,Range.writtenSlots,List.contains_iff_mem]

/-- A selected input retains its actual slot value and occupancy on every
    reachable reference-machine visit. A returning call may replace all
    passed slots on either edge. A selected input is outside that list. -/
private theorem reference_kept (all : proc.code.all (keeps i) = true)
    (trace : Optimize.Visit (Range.RawStep proc policy) start pc s) : s[i]? = start[i]? := by
  induction trace with
  | entry => rfl
  | next _ edge prior =>
    apply Eq.trans _ prior
    cases edge with
    | jump | windowRefused => rfl
    | op atPC raw =>
      obtain ⟨changed,known,outside⟩ := untouched_on_edge (kept_at all atPC) _
      exact Range.reference_writes raw known i outside
    | call atPC _ returned =>
      apply Range.call_other
      simpa [untouched,Range.writtenSlots,List.contains_iff_mem] using kept_at all atPC

theorem reference_slot (selected : i ∈ select proc)
    (trace : Optimize.Visit (Range.RawStep proc policy) start pc s) : s[i]? = start[i]? :=
  reference_kept (selected_keeps selected) trace

/-- An input kept by local instructions preserves the complete caller-supplied
    scalar at every visit in the callee, on either edge. -/
theorem readOnly_reference_slot (certified : readOnly proc i = true)
    (trace : Optimize.Visit (Range.RawStep proc policy) start pc s) : s[i]? = start[i]? :=
  reference_kept (Bool.and_eq_true_iff.mp certified).2 trace

/-- Two certified parameters that begin with the same input still agree at
    every reference-machine visit, including the ordinary return site. -/
theorem readOnly_pair (left : readOnly proc i = true) (right : readOnly proc j = true)
    (inputs : start[i]? = start[j]?) (trace : Optimize.Visit (Range.RawStep proc policy) start pc s) :
    s[i]? = s[j]? := by
  rw [readOnly_reference_slot left trace, readOnly_reference_slot right trace, inputs]

/-- On an ordinary return the machine writes the actuals back in order.
    Writing an unchanged duplicate has exactly the effect of writing it once. -/
theorem restore_pair (caller returned : Slots) (slot : Nat) (same : returned[0]! = returned[1]!) :
    restoreArgs (moveArgs caller [slot,slot]) [slot,slot] returned =
      restoreArgs (moveArgs caller [slot]) [slot] returned := by
  simp [restoreArgs, moveArgs, List.zipIdx, Array.set!_eq_setIfInBounds, same]

end Vive.Values.WordInputs
