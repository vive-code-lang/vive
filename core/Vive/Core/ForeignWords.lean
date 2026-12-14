import Vive.Core.ScalarForwarding

namespace Vive.Core.Foreign
open Reference

/-- The host chooses its status, staged words and external effects. This projection
    gives the returned Core slots for an ordinary word-ABI completion. -/
def returnedWords (d : Proc) (entry : Slots) (ok : Bool) (staged : Nat → UInt64) : Slots :=
  Array.ofFn fun i : Fin d.args.length =>
    let s := d.args[i.val]
    if !d.liveOnExit ok s then none
    else if s.live && !editsInput d s then entry[i.val]! else some (.word (staged i.val))

private theorem returned_at (slot : d.args[i]? = some s) :
    (returnedWords d entry ok staged)[i]? =
      some (if !d.liveOnExit ok s then none
            else if s.live && !editsInput d s then entry[i]! else some (Value.word (staged i))) := by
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
    have facts : editsInput d s = false ∧ s.live = true ∧ s.ty.isScalar ∧ d.liveOnExit true s ∧ d.liveOnExit false s := by
      simpa [retainedInput,slot,Bool.and_assoc] using (Bool.and_eq_true_iff.mp retained).2
    rw [returned_at slot]
    cases ok <;> simp [facts.1,facts.2.1,facts.2.2.2.1,facts.2.2.2.2]

/-- The caller sees the identical full slot even when several positions refer to
    it, on every status and for every choice of staged provider words. Foreign
    word leaves take no byte windows. The conclusion concerns only this caller slot. -/
theorem caller_input (args : List Nat) (caller : Slots)
    (protectedInputs : ∀ j, (i,j) ∈ args.zipIdx → retainedInput d j = true) :
    (restoreArgs (moveArgs caller args) args
      (returnedWords d ((args.map fun a => caller[a]!).toArray) ok staged))[i]? = caller[i]? := by
  apply Range.restore_preserves_slot
  intro j pair
  have kept := returned_input (entry := (args.map fun a => caller[a]!).toArray)
    (ok := ok) (staged := staged) (protectedInputs j pair)
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,kept]
  change (args.map fun a => caller[a]!).toArray[j]! = caller[i]!
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,atArg]
  rfl

/-- A certified ordinary caller may forward a slot to a foreign word leaf.
    Every occurrence must satisfy the same two-exit rule as a direct call. -/
theorem forwarded_input (found : p.procs.find? (·.decl.name == name) = some proc)
    (host : proc.decl.nativeLeaf.isSome = true)
    (closed : formals.all (ScalarInputs.validates p formals) = true)
    (permitted : ScalarInputs.permits d formals i (.step (.call name types args []) yes no) = true) :
    (restoreArgs (moveArgs caller args) args
      (returnedWords proc.decl ((args.map fun a => caller[a]!).toArray) ok staged))[i]? = caller[i]? := by
  apply caller_input
  intro j pair
  have passed := List.all_eq_true.mp permitted (i,j) pair
  have member : formals.contains (name,j) = true := by simpa using passed
  have checked := List.all_eq_true.mp closed (name,j) (List.contains_iff_mem.mp member)
  have details : retainedInput proc.decl j = true ∧ proc.code.all (ScalarInputs.permits proc.decl formals j) = true := by
    simpa [ScalarInputs.validates,found,ScalarInputs.eligible,host] using checked
  exact details.1

end Vive.Core.Foreign
