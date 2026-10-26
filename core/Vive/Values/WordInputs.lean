import Vive.Values.RangeReference

namespace Vive.Values.WordInputs
open Reference

/-- The success footprint covers writes on both edges. Unknown operations
    keep the parameter by reference. -/
private def untouched (i : Nat) (op : Op) :=
  (Range.writtenSlots true op).any fun changed => !changed.contains i

private def keeps (i : Nat) : Instr → Bool
  | .step op .. => untouched i op
  | _ => true

def select (proc : CheckedProc) : List Nat :=
  proc.decl.args.zipIdx.filterMap fun (s,i) =>
    if s.live && s.ty == .word && proc.code.all (keeps i) then some i else none

private theorem kept_at {proc : CheckedProc} {i pc yes no : Nat} {op : Op}
    (selected : i ∈ select proc) (atPC : proc.code[pc]? = some (.step op yes no)) : untouched i op = true := by
  obtain ⟨⟨slot,j⟩,_,picked⟩ := List.mem_filterMap.mp selected
  change (if slot.live && slot.ty == .word && proc.code.all (keeps j) then some j else none) = some i at picked
  split at picked <;> rename_i eligible
  · cases Option.some.inj picked
    obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
    have kept := (Array.all_eq_true.mp (Bool.and_eq_true_iff.mp eligible).2) pc bound
    simpa [same,keeps] using kept
  · contradiction

private theorem on_edge {op : Op} {i : Nat} (kept : untouched i op = true) (ok : Bool) :
    ∃ changed, Range.writtenSlots ok op = some changed ∧ i ∉ changed := by
  cases op <;> cases ok <;> simp_all [untouched,Range.writtenSlots,List.contains_iff_mem]

/-- A selected input retains its actual slot value and occupancy on every
    reachable reference-machine visit. A returning call may replace all
    passed slots on either edge. A selected input is outside that list. -/
theorem reference_slot (selected : i ∈ select proc)
    (trace : Optimize.Visit (Range.RawStep proc policy) start pc s) : s[i]? = start[i]? := by
  induction trace with
  | entry => rfl
  | next _ edge prior =>
    apply Eq.trans _ prior
    cases edge with
    | jump | windowRefused => rfl
    | op atPC raw =>
      obtain ⟨changed,known,outside⟩ := on_edge (kept_at selected atPC) _
      exact Range.reference_writes raw known i outside
    | call atPC _ returned =>
      apply Range.call_other
      simpa [untouched,Range.writtenSlots,List.contains_iff_mem] using kept_at selected atPC

end Vive.Values.WordInputs
