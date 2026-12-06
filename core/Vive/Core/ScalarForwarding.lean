import Vive.Core.WordInputs
import Vive.Core.ScalarInputs.Plan
import Vive.Core.ScalarInputs.Preservation
import Vive.Core.RangeHistory
import Vive.Core.SlotUseReference

namespace Vive.Core.ScalarInputs
open Reference

private theorem written_on_edge {op : Op} {i : Nat}
    (kept : (written true op).any (fun changed => !changed.contains i)) (ok : Bool) :
    ∃ changed, written ok op = some changed ∧ i ∉ changed := by
  have policy : written ok op = written true op ∨
      (written ok op = Range.writtenSlots ok op ∧ written true op = Range.writtenSlots true op) := by
    unfold written
    split <;> first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩
  rcases policy with same | ⟨edge,success⟩
  · rw [same]
    cases h : written true op with
    | none => simp [h] at kept
    | some xs => exact ⟨xs,rfl,by simpa [h,List.contains_iff_mem] using kept⟩
  · rw [edge]
    rw [success] at kept
    exact Range.preservesSlot_on_edge kept ok

/-- Identical operands need only the result initialization. The other
    expansion can restore only its three actuals, on either return edge. -/
theorem relation_lowering_keeps (slots returned : Slots) (dst a b i : Nat)
    (outside : i ∉ [a,b,dst]) :
    let initial := slots.set! dst (some (.word 1))
    (if a == b then initial else
      restoreArgs (moveArgs initial [a,b,dst]) [a,b,dst] returned)[i]? = slots[i]? := by
  dsimp only
  have hd : i ∉ [dst] := fun h => outside (List.mem_cons_of_mem a (List.mem_cons_of_mem b h))
  split
  · exact Range.set_other dst _ i hd
  · exact (Range.call_other _ _ _ _ outside).trans (Range.set_other dst _ i hd)

/-- The scalar write summary covers the real updates on both return edges. -/
theorem reference_writes (raw : runOp policy s m op = .ok out)
    (known : written out.ok op = some changed) :
    ∀ i, i ∉ changed → out.slots[i]? = s[i]? := by
  cases op <;> try exact Range.reference_writes raw known
  case host h =>
    rcases (Reference.host_frame raw).2 with same | ⟨d,v,dest,setSlots⟩
    · intro i _
      simp only [same]
    · have footprint : changed = [d] := by
        simpa [written,dest] using known.symm
      subst changed
      intro i outside
      rw [setSlots]
      exact Range.set_other d (some v) i outside
  case joinStart => cases raw; exact fun _ _ => rfl
  case init dst capacity | sinit dst capacity =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    dsimp only at done
    split at done <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact Range.set_other dst _
  case borrowCell dst store index =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> try contradiction
    all_goals dsimp only [Bind.bind, Except.bind, Pure.pure] at done
    all_goals repeat' first | split at done | contradiction
    all_goals cases done <;> cases known
    all_goals first | exact Range.set_other dst _ | exact fun _ _ => rfl
  case borrow dst source path =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨indirect,fields⟩ := path
    cases indirect <;> cases known
    exact Range.set_other dst _
  case openSlice dst source start count =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    dsimp only at next
    split at next <;> obtain ⟨_,sourceOK,next⟩ := Result.bind_ok next <;> cases sourceOK
    all_goals
      obtain ⟨_,_,next⟩ := Result.bind_ok next
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      split at done <;> cases done <;> cases known
      all_goals first | exact fun _ _ => rfl | exact Range.set_other dst _
  case relateRefs => cases raw

/-- The caller's saved byte descriptor replaces the narrowed child on
    either return edge, independently of the callee's final formal. -/
theorem restored_parent (returned : Slots) (others : List (Nat × ByteView)) (position : Nat)
    (parent : ByteView) (inside : position < returned.size)
    (last : ∀ pair ∈ others, pair.1 ≠ position) :
    (restoreParents ((position,parent) :: others) returned)[position]? = some (some (.byteView parent)) := by
  change (restoreParents others (returned.set! position (some (.byteView parent))))[position]? = _
  rw [Reference.restoreParents_other _ _ last]
  simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside]

private theorem entry_plain (done : prepareCall s args windows = .ok (some (actual,parents)))
    (plain : ∀ w ∈ windows, w.position ≠ j) (pair : (i,j) ∈ args.zipIdx) :
    (entrySlots proc actual)[j]? = some s[i]! ∧ ∀ p ∈ parents, p.1 ≠ j := by
  obtain ⟨same,outside⟩ := prepare_plain done plain
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  have inside := (List.getElem?_eq_some_iff.mp atArg).1
  refine ⟨?_,outside⟩
  rw [entrySlots,Array.getElem?_append_left (by simpa [prepare_size done] using inside),
    same,List.getElem?_toArray,List.getElem?_map,atArg]
  rfl

private theorem folded_slot (proj : Option Value → α) (s returned : Slots) (pairs : List (Nat × Nat)) (inside : i < s.size)
    (starts : (s[i]?).map proj = some value ∨ ∃ j, (i,j) ∈ pairs)
    (same : ∀ j, (i,j) ∈ pairs → proj returned[j]! = value) :
    ((pairs.foldl (fun (s : Slots) (a,k) => s.set! a returned[k]!) s)[i]?).map proj = some value := by
  induction pairs generalizing s with
  | nil => simpa using starts
  | cons p rest ih =>
    obtain ⟨a,k⟩ := p
    apply ih (s.set! a returned[k]!) (by simpa [Array.set!_eq_setIfInBounds] using inside) ?_
      (fun j h => same j (List.mem_cons_of_mem _ h))
    by_cases hit : i = a
    · subst a
      left
      simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside,same k (by simp)]
    · rcases starts with initial | ⟨j,member⟩
      · left
        simpa [Array.set!_eq_setIfInBounds,Ne.symm hit] using initial
      · right
        exact ⟨j,(List.mem_cons.mp member).resolve_left (by simp [hit])⟩

theorem restoreArgs_preserves (proj : Option Value → α) (s returned : Slots) (args : List Nat)
    (same : ∀ j, (i,j) ∈ args.zipIdx → proj returned[j]! = proj s[i]!) :
    ((restoreArgs (moveArgs s args) args returned)[i]?).map proj = (s[i]?).map proj := by
  by_cases passed : i ∈ args
  · by_cases inside : i < s.size
    · rw [Array.getElem?_eq_getElem inside,← getElem!_pos s i inside]
      apply folded_slot proj _ _ _ (by simpa [moveArgs_size] using inside) _ same
      right
      obtain ⟨j,atArg⟩ := List.mem_iff_getElem?.mp passed
      exact ⟨j,List.mem_zipIdx_iff_getElem?.mpr atArg⟩
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt inside),Array.getElem?_eq_none]
      simpa [restoreArgs_size,moveArgs_size] using Nat.le_of_not_gt inside
  · rw [Range.call_other s returned args i passed]

theorem restoreArgs_preserves_slot (s returned : Slots) (args : List Nat)
    (same : ∀ j, (i,j) ∈ args.zipIdx → returned[j]! = s[i]!) :
    (restoreArgs (moveArgs s args) args returned)[i]? = s[i]? := by
  simpa using restoreArgs_preserves id s returned args same

theorem restore_projection (proj : Option Value → α) (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (same : ∀ j, (i,j) ∈ args.zipIdx → windows.any (·.position == j) = false ∧
      (returned[j]?).map proj = ((entrySlots callee values)[j]?).map proj) :
    ((restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]?).map proj = (s[i]?).map proj := by
  apply restoreArgs_preserves proj
  intro j pair
  obtain ⟨none,kept⟩ := same j pair
  have plain : ∀ w ∈ windows, w.position ≠ j := by
    intro w member equal
    have present : windows.any (·.position == j) = true :=
      List.any_eq_true.mpr ⟨w,member,by simp [equal]⟩
    rw [none] at present
    contradiction
  obtain ⟨initial,outside⟩ := entry_plain (proc := callee) prepared plain pair
  rw [initial] at kept
  change (returned[j]?).map proj = some (proj s[i]!) at kept
  obtain ⟨v,read,eq⟩ := Option.map_eq_some'.mp kept
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Reference.restoreParents_other _ _ outside,read]
  exact eq

theorem restore_plain (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (same : ∀ j, (i,j) ∈ args.zipIdx → windows.any (·.position == j) = false ∧
      returned[j]? = (entrySlots callee values)[j]?) :
    (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  simpa using restore_projection (i := i) (callee := callee) (returned := returned) id prepared (by simpa using same)

private theorem permitted_at {proc : CheckedProc} {pc : Nat} (all : proc.code.all (permits formals i) = true)
    (atPC : proc.code[pc]? = some instr) : permits formals i instr = true := by
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
  simpa [same] using Array.all_eq_true.mp all pc bound

theorem primitive_keeps (raw : runOp policy s m op = .ok out)
    (rule : primitiveKeeps i op = true) : out.slots[i]? = s[i]? := by
  cases summary : written true op with
  | some changed =>
    have kept : (written true op).any (fun xs => !xs.contains i) := by
      simpa [primitiveKeeps, summary] using rule
    obtain ⟨js, known, outside⟩ := written_on_edge kept out.ok
    exact reference_writes raw known i outside
  | none =>
    have unknown : Range.writtenSlots true op = none := by cases op <;> first | exact summary | rfl | contradiction
    exact SlotUse.unlisted_frame unknown (by simpa [primitiveKeeps, summary] using rule) raw

private theorem plan_slot (closed : formals.all (validates p formals) = true)
    (path : History p policy proc start pc s) :
    ∀ i, proc.code.all (permits formals i) = true → s[i]? = start[i]? := by
  induction path with
  | entry => intro _ _; rfl
  | jump _ _ prior | windowRefused _ _ _ prior => exact prior
  | @op proc start pc s op yes no m out _ atPC raw prior =>
    intro i row
    have permit := permitted_at row atPC
    have rule : primitiveKeeps i op = true := by cases op <;> first | exact permit | cases raw
    exact (primitive_keeps raw rule).trans (prior i row)
  | @call proc start pc s name types args windows yes no values parents callee ret returned ok
      _ atPC prepared found _ _ prior child =>
    intro i row
    apply Eq.trans _ (prior i row)
    apply restore_plain (callee := callee) prepared
    intro j pair
    have passed := List.all_eq_true.mp (permitted_at row atPC) (i,j) pair
    have both : formals.contains (name,j) = true ∧ windows.any (·.position == j) = false := by
      simpa using passed
    have allowed := List.all_eq_true.mp closed (name,j) (List.contains_iff_mem.mp both.1)
    have calleeRow : eligible callee j = true ∧ callee.code.all (permits formals j) = true := by
      simpa [validates,found] using allowed
    exact ⟨both.2,child j calleeRow.2⟩

/-- Every selected private word retains its input on every reference visit. -/
theorem planFormal_slot (found : p.procs.find? (·.decl.name == name) = some proc)
    (member : (name,i) ∈ planFormals (buildPlan p)) (path : History p policy proc start pc s) :
    s[i]? = start[i]? := by
  have closed := buildPlan_closed p
  have row : eligible proc i = true ∧ proc.code.all (permits (planFormals (buildPlan p)) i) = true := by
    simpa [validates,found] using List.all_eq_true.mp closed (name,i) member
  exact plan_slot closed path i row.2

/-- Literal and repeated actuals retain their value and occupancy at every
    reference-machine visit, including calls that return on the error edge. -/
theorem preserves_slot (found : p.procs.find? (·.decl.name == name) = some proc)
    (accepted : preserves p proc i = true) (path : History p policy proc start pc s) :
    s[i]? = start[i]? := by
  have named := List.find?_some (p := fun q : CheckedProc => q.decl.name == name) found
  have resolved : proc.decl.name = name := beq_iff_eq.mp named
  subst name
  rcases Bool.or_eq_true_iff.mp accepted with leaf | forwarded
  · exact WordInputs.readOnly_reference_slot (Bool.and_eq_true_iff.mp leaf).2 (Range.history_visit path)
  · let formals := forwardingPlan p (proc.decl.name,i)
    change (formals.contains (proc.decl.name,i) && formals.all (validates p formals)) = true at forwarded
    obtain ⟨member,closed⟩ := Bool.and_eq_true_iff.mp forwarded
    have allowed := List.all_eq_true.mp closed _ (List.contains_iff_mem.mp member)
    have row : eligible proc i = true ∧ proc.code.all (permits formals i) = true := by
      simpa [validates,found] using allowed
    exact plan_slot closed path i row.2

/-- Omitting a certified formal's writeback preserves its value and occupancy on either ordinary exit. -/
theorem retainsFormal_slot (found : p.procs.find? (·.decl.name == name) = some proc)
    (retained : retainsFormal p proc i = true) (path : History p policy proc start pc s) :
    s[i]? = start[i]? := by
  rcases Bool.or_eq_true_iff.mp retained with localKept | forwarded
  · exact WordInputs.reference_kept (Bool.and_eq_true_iff.mp localKept).2 (Range.history_visit path)
  · exact preserves_slot found (Bool.and_eq_true_iff.mp forwarded).2 path

end Vive.Core.ScalarInputs
