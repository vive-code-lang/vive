import Vive.Values.ScalarForwarding

namespace Vive.Values.Foreign
open Reference

/-- The host chooses its status, staged words and external effects. This projection
    gives the returned Core slots for an ordinary word-ABI completion. -/
def returnedWords (d : Proc) (entry : Slots) (ok : Bool) (staged : Nat → UInt64) : Slots :=
  Array.ofFn fun i : Fin d.args.length =>
    let s := d.args[i.val]
    if !d.liveOnExit ok s then none
    else if s.live then entry[i.val]! else some (.word (staged i.val))

private theorem returned_at (slot : d.args[i]? = some s) :
    (returnedWords d entry ok staged)[i]? =
      some (if !d.liveOnExit ok s then none
            else if s.live then entry[i]! else some (Value.word (staged i))) := by
  obtain ⟨bound,equal⟩ := List.getElem?_eq_some_iff.mp slot
  simp [returnedWords,Array.getElem?_ofFn,bound,equal]

/-- The staging projection populates exactly the vacant formals selected by the
    same write list that the C emitter uses. -/
theorem staged_word (slot : d.args[i]? = some s) (vacant : s.live = false) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔
      (returnedWords d entry ok staged)[i]? = some (some (Value.word (staged i))) := by
  rw [mem_exitWrites,returned_at slot]
  cases live : d.liveOnExit ok s <;> simp_all [Proc.liveOnExit]

theorem returned_input (retained : retainedInput d i = true) :
    (returnedWords d entry ok staged)[i]? = some entry[i]! := by
  cases slot : d.args[i]? with
  | none => simp [retainedInput,slot] at retained
  | some s =>
    have facts : s.live = true ∧ s.ty == .word ∧ d.liveOnExit true s ∧ d.liveOnExit false s := by
      simpa [retainedInput,slot,Bool.and_assoc] using (Bool.and_eq_true_iff.mp retained).2
    rw [returned_at slot]
    cases ok <;> simp [facts.1,facts.2.2.1,facts.2.2.2]

/-- The caller sees the identical full slot even when several positions refer to
    it, on every status and for every choice of staged provider words. Foreign
    word leaves take no byte windows. The conclusion concerns only this caller slot. -/
theorem caller_input (args : List Nat) (caller : Slots)
    (protectedInputs : ∀ j, (i,j) ∈ args.zipIdx → retainedInput d j = true) :
    (restoreArgs (moveArgs caller args) args
      (returnedWords d ((args.map fun a => caller[a]!).toArray) ok staged))[i]? = caller[i]? := by
  apply ScalarInputs.restoreArgs_preserves_slot
  intro j pair
  have kept := returned_input (entry := (args.map fun a => caller[a]!).toArray)
    (ok := ok) (staged := staged) (protectedInputs j pair)
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,kept]
  change (args.map fun a => caller[a]!).toArray[j]! = caller[i]!
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,atArg]
  rfl

end Vive.Values.Foreign
