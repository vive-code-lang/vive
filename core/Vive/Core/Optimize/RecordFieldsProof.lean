import Vive.Core.Optimize.RecordFields.Transfer
import Vive.Core.Optimize.OutputCommitProof
import Vive.Core.Reference.InstructionStep
import Vive.Core.Range.Restoration

namespace Vive.Core.RecordFields
open Reference

private def scatter (s : Slots) (entries : List (Nat × Value)) : Slots :=
  entries.foldl (fun frame e => frame.set! e.1 (some e.2)) s

private theorem scatter_away (s : Slots) (entries : List (Nat × Value))
    (away : i ∉ entries.map Prod.fst) : (scatter s entries)[i]? = s[i]? := by
  exact Range.assigned_other s entries some fun _ m eq => away (eq ▸ List.mem_map_of_mem m)

private theorem scatter_member (s : Slots) (entries : List (Nat × Value))
    (unique : (entries.map Prod.fst).Nodup) (member : (i, v) ∈ entries)
    (inside : i < s.size) : (scatter s entries)[i]? = some (some v) := by
  induction entries generalizing s with
  | nil => simp at member
  | cons entry rest ih =>
    obtain ⟨j, x⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp member with same | inRest
    · cases same
      change (scatter (s.set! i (some v)) rest)[i]? = some (some v)
      rw [scatter_away _ _ unique.1]
      simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside]
    · apply ih _ unique.2 inRest
      simpa [Array.set!_eq_setIfInBounds] using inside

/-- Opening exposes the original resident in each distinct field slot,
    including the same allocation identity and payload. -/
theorem unpack_resident (record : liveAt s root = .ok (.record values))
    (unique : ((fields.zip values).map Prod.fst).Nodup)
    (member : (i, v) ∈ fields.zip values) (inside : i < s.size) :
    ∃ out, runOp policy s mem (.unpack root fields) = .ok out ∧
      out.slots[i]? = some (some v) ∧ out.mem = mem := by
  let next := scatter (s.set! root none) (fields.zip values)
  refine ⟨⟨true, next, mem⟩, ?_, ?_, rfl⟩
  · simp [runOp, record, next, scatter, bind, Except.bind, pure, Except.pure]
  · apply scatter_member _ _ unique member
    simpa [Array.set!_eq_setIfInBounds] using inside

/-- Opening makes the original record slot vacant. -/
theorem unpack_parks_root (record : liveAt s root = .ok (.record values))
    (apart : root ∉ (fields.zip values).map Prod.fst) (inside : root < s.size) :
    ∃ out, runOp policy s mem (.unpack root fields) = .ok out ∧
      out.slots[root]? = some none := by
  let next := scatter (s.set! root none) (fields.zip values)
  refine ⟨⟨true, next, mem⟩, ?_, ?_⟩
  · simp [runOp, record, next, scatter, bind, Except.bind, pure, Except.pure]
  · change (scatter (s.set! root none) (fields.zip values))[root]? = some none
    rw [scatter_away _ _ apart]
    simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside]

/-- A closing pack returns the current residents in field order, even when
    the body replaced an owner. Reassembly leaves allocation state unchanged. -/
theorem pack_current (gather : fields.mapM (liveAt s) = .ok values) (inside : root < s.size) :
    ∃ out, runOp policy s mem (.pack root fields) = .ok out ∧
      out.slots[root]? = some (some (.record values)) ∧ out.mem = mem := by
  let cleared := moveArgs s fields
  refine ⟨⟨true, cleared.set! root (some (.record values)), mem⟩, ?_, ?_, rfl⟩
  · simp [runOp, gather, cleared, moveArgs, bind, Except.bind, pure, Except.pure]
  · simp [cleared,moveArgs_size,inside]

/-- Opening a one-field nominal value exposes that exact resident and parks
    the wrapper. No allocation or descriptor conversion occurs. -/
theorem open_single (record : liveAt s root = .ok (.record [v])) :
    runOp policy s mem (.unpack root [field]) =
      .ok ⟨true,(s.set! root none).set! field (some v),mem⟩ := by
  simp [runOp,record,bind,Except.bind,pure,Except.pure]

/-- A checked callee receives the original resident at the chosen argument
    position, including its backing identity. The caller saves no projected
    window and execution enters the callee with the same memory. -/
theorem field_call_entry {caller callee : CheckedProc} {slots : Slots} {front later : List Nat}
    (edge : caller.code[pc]? = some (.step (.call name types (front ++ field :: later) []) yes no))
    (target : Machine.findProc program name = .ok callee) (ordinary : callee.decl.nativeLeaf.isSome = false)
    (resident : slots[field]? = some (some v)) :
    ∃ child k, Machine.advance program policy ⟨caller,pc,slots⟩ stack mem = .ok (.next child (k :: stack) mem) ∧
      child.slots[front.length]? = some (some v) ∧ k.parents = [] ∧ k.yes = yes ∧ k.no = no := by
  let args := front ++ field :: later
  let values := gatherArgs slots args
  let child := Machine.frame callee values
  let k := Machine.Frame.save ⟨caller,pc,slots⟩ args [] yes no
  refine ⟨child,k,?_,?_,rfl,rfl,rfl⟩
  · exact Machine.advance_call edge (prepare_empty ..) target ordinary
  · have arg : args[front.length]? = some field := by simp [args,List.getElem?_append_right]
    have value : slots[field]! = some v := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,resident]; rfl
    change (entrySlots callee values)[front.length]? = _
    simp only [values,entrySlots_actual arg]
    exact congrArg some value

/-- For either ordinary outcome the real return edge restores the callee's
    exact field slot, including vacancy after transfer. The unpassed original
    root keeps its parked state. -/
theorem field_call_return {caller callee : CheckedProc} {slots returned : Slots} {front later : List Nat}
    (edge : callee.code[pc]? = some (.ret ok)) (valid : field < slots.size)
    (unique : (front ++ field :: later).count field = 1) (outside : root ∉ front ++ field :: later) :
    let args := front ++ field :: later
    let saved := moveArgs slots args
    let k : Machine.Continuation := ⟨⟨caller,atPC,saved⟩,args,[],yes,no⟩
    let out := restoreArgs saved args returned
    Machine.advance program policy ⟨callee,pc,returned⟩ (k :: stack) mem =
      .ok (.next ⟨caller,if ok then yes else no,out⟩ stack mem) ∧
    out[field]? = some returned[front.length]! ∧ out[root]? = slots[root]? := by
  dsimp only
  refine ⟨?_,?_,Range.call_other _ _ _ _ outside⟩
  · simp [Machine.advance,edge,restoreParents,bind,Except.bind,pure,Except.pure]
  · have tail : field ∉ later := by
      simp only [List.count_append,List.count_cons_self] at unique
      apply List.count_eq_zero.mp
      omega
    exact Range.restore_last_actual _ _ _ _ _ (by simpa only [moveArgs_size] using valid) tail

/-- Restoring the wrapper on refusal uses the current resident, including a
    replacement returned by its callee. The projected local becomes vacant. -/
theorem close_single (resident : liveAt s field = .ok v) :
    runOp policy s mem (.pack root [field]) =
      .ok ⟨true,(s.set! field none).set! root (some (.record [v])),mem⟩ := by
  simp [runOp,resident,bind,Except.bind,pure,Except.pure]

private def occupied (s : Slots) (i : Nat) := s[i]?.join.isSome

private theorem packed_occupancy (s : Slots) (values : List Value)
    (rr : root < s.size) (ff : field < s.size) (apart : root ≠ field)
    (held : occupied s field = resident) (closed : occupied s root = restored)
    (allowed : packedState root field dst fields resident restored = some (nextHeld,nextClosed)) :
    let out := (moveArgs s fields).set! dst (some (.record values))
    occupied out field = nextHeld ∧ occupied out root = nextClosed := by
  have packed {i : Nat} (bound : i < s.size) :
      occupied ((moveArgs s fields).set! dst (some (.record values))) i =
        (dst == i || (!fields.contains i && occupied s i)) := by
    by_cases same : dst = i
    · subst dst
      simp [occupied,moveArgs_size,bound]
    · rw [occupied,Range.set_other _ _ i (by simp [Ne.symm same]),moveArgs_join]
      by_cases sent : i ∈ fields <;> simp [occupied,same,sent]
  simp only [packed ff,packed rr,held,closed]
  unfold packedState at allowed
  split at allowed <;> try contradiction
  split at allowed
  · split at allowed <;> simp_all
  · split at allowed
    · split at allowed <;> simp_all
    · simp_all

/-- Neither the local nor its root occurs in any other opening. -/
theorem Plan.separate_other {plan other : Plan} {opens : List Plan} (cert : plan.separate opens field input = true) (present : other ∈ opens)
    (distinct : other.root ≠ plan.root) :
    other.root ≠ field ∧ plan.root ∉ other.fields ∧ field ∉ other.fields := by
  simp only [Plan.separate,Bool.and_eq_true] at cert
  have item := List.all_eq_true.mp cert.2 other present
  simpa [distinct,and_assoc] using item

/-- A normal return has the predicted tag, leaves the field vacant and
    restores the root exactly when the declared exit requires it. Packs
    and jumps preserve allocation memory. -/
theorem transferTail_returns {p : CheckedProc} {input : Slot}
    (cert : transferTail p input root field pc resident restored budget = some exit)
    (rr : root < slots.size) (ff : field < slots.size) (apart : root ≠ field)
    (held : slots[field]?.join.isSome = resident) (closed : slots[root]?.join.isSome = restored)
    (actual : Machine.exec program policy fuel ⟨p,pc,slots⟩ [] mem = .ok (.returned tag out,lastMem)) :
    tag = exit ∧ out[field]?.join.isSome = false ∧ out[root]?.join.isSome = p.decl.liveOnExit tag input ∧ lastMem = mem := by
  let holds (s : Slots) (st : Bool × Bool) :=
    s.size = slots.size ∧ occupied s field = st.1 ∧ occupied s root = st.2
  have step (s : Slots) (st : Bool × Bool) (d : Nat) (fs : List Nat) (vs : List Value)
      (next : Bool × Bool) (h : holds s st) (pack : packedState root field d fs st.1 st.2 = some next) :
      holds ((moveArgs s fs).set! d (some (.record vs))) next := by
    refine ⟨by simp [moveArgs_size,h.1],?_⟩
    exact packed_occupancy s vs (by rwa [h.1]) (by rwa [h.1]) apart h.2.1 h.2.2 pack
  obtain ⟨_,⟨_,current,final⟩,done,same⟩ :=
    OutputCommit.tail_exec (state := (resident,restored)) holds step ⟨rfl,held,closed⟩ cert (by simp) actual
  simp at done
  exact ⟨done.2,current.trans done.1.1,final.trans done.1.2,same⟩

end Vive.Core.RecordFields
