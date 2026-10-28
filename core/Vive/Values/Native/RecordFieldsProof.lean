import Vive.Values.Native.RecordFields
import Vive.Values.Native.OutputCommitProof
import Vive.Values.Reference.Machine
import Vive.Values.RangeReference

namespace Vive.Values.Native.RecordFields
open Reference

private def scatter (s : Slots) (entries : List (Nat × Value)) : Slots :=
  entries.foldl (fun frame e => frame.set! e.1 (some e.2)) s

private theorem scatter_away (s : Slots) (entries : List (Nat × Value))
    (away : i ∉ entries.map Prod.fst) : (scatter s entries)[i]? = s[i]? := by
  induction entries generalizing s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨j, x⟩ := entry
    simp only [List.map_cons, List.mem_cons, not_or] at away
    change (scatter (s.set! j (some x)) rest)[i]? = s[i]?
    rw [ih _ away.2]
    simp [Array.set!_eq_setIfInBounds, Ne.symm away.1]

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

private theorem clear_size (s : Slots) (fields : List Nat) :
    (fields.foldl (fun a i => a.set! i none) s).size = s.size := by
  induction fields generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simpa [List.foldl_cons, Array.set!_eq_setIfInBounds] using ih (s.set! i none)

/-- A closing pack returns the current residents in field order, even when
    the body replaced an owner. Reassembly leaves allocation state unchanged. -/
theorem pack_current (gather : fields.mapM (liveAt s) = .ok values) (inside : root < s.size) :
    ∃ out, runOp policy s mem (.pack root fields) = .ok out ∧
      out.slots[root]? = some (some (.record values)) ∧ out.mem = mem := by
  let cleared := fields.foldl (fun a i => a.set! i none) s
  refine ⟨⟨true, cleared.set! root (some (.record values)), mem⟩, ?_, ?_, rfl⟩
  · simp [runOp, gather, cleared, bind, Except.bind, pure, Except.pure]
  · have fits : root < cleared.size := by
      change root < (fields.foldl (fun a i => a.set! i none) s).size
      rw [clear_size]
      exact inside
    simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt fits]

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
    (target : Machine.findProc program name = .ok callee) (ordinary : callee.decl.foreignSymbol.isSome = false)
    (resident : slots[field]? = some (some v)) :
    ∃ child k, Machine.advance program policy ⟨caller,pc,slots⟩ stack mem = .ok (.next child (k :: stack) mem) ∧
      child.slots[front.length]? = some (some v) ∧ k.parents = [] ∧ k.yes = yes ∧ k.no = no := by
  let args := front ++ field :: later
  let values := (args.map (fun i => slots[i]!)).toArray
  let child := Machine.frame callee values
  let k : Machine.Continuation := ⟨⟨caller,pc,moveArgs slots args⟩,args,[],yes,no⟩
  refine ⟨child,k,?_,?_,rfl,rfl,rfl⟩
  · simp [Machine.advance,edge,prepare_empty,target,ordinary,args,child,values,k,bind,Except.bind,pure,Except.pure]
  · have bound : front.length < values.size := by simp [values,args]
    have arg : args[front.length]? = some field := by simp [args,List.getElem?_append_right]
    have value : slots[field]! = some v := by rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,resident]; rfl
    change (values ++ Array.replicate callee.decl.locals.length none)[front.length]? = _
    rw [Array.getElem?_append_left bound]
    simp only [values,List.getElem?_toArray,List.getElem?_map,arg]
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

private theorem cleared_at (s : Slots) (fields : List Nat) (valid : i < s.size) :
    (moveArgs s fields)[i]? = if i ∈ fields then some none else s[i]? := by
  induction fields generalizing s with
  | nil => simp [moveArgs]
  | cons a rest ih =>
    change (moveArgs (s.set! a none) rest)[i]? = _
    rw [ih (s.set! a none) (by simpa [Array.set!_eq_setIfInBounds] using valid)]
    by_cases tail : i ∈ rest
    · simp [tail]
    · by_cases same : i=a
      · subst a; simp [tail,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt valid]
      · simp [tail,same,Ne.symm same,Array.set!_eq_setIfInBounds]

private theorem packed_occupancy (s : Slots) (values : List Value)
    (rr : root < s.size) (ff : field < s.size) (apart : root ≠ field)
    (held : occupied s field = resident) (closed : occupied s root = restored)
    (allowed : packedState root field dst fields resident restored = some (nextHeld,nextClosed)) :
    let out := (moveArgs s fields).set! dst (some (.record values))
    occupied out field = nextHeld ∧ occupied out root = nextClosed := by
  let out := (moveArgs s fields).set! dst (some (.record values))
  have other {i : Nat} (inside : i < s.size) (away : i ≠ dst) :
      out[i]? = if i ∈ fields then some none else s[i]? := by
    simp only [out,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm away)]
    exact cleared_at s fields inside
  by_cases df : dst=field
  · simp [packedState,df] at allowed
  by_cases hasRoot : root ∈ fields
  · simp [packedState,df,hasRoot] at allowed
  by_cases dr : dst=root
  · subst dst
    by_cases usable : resident = true ∧ fields = [field]
    · rcases usable with ⟨live,rfl⟩
      simp [packedState,df,hasRoot,live] at allowed
      rcases allowed with ⟨rfl,rfl⟩
      have f := other ff (Ne.symm apart)
      have valid : root < (moveArgs s [field]).size := by simpa only [moveArgs_size] using rr
      simp [occupied,out,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt valid,
        cleared_at s [field] ff,apart,Ne.symm apart]
    · simp [packedState,df,hasRoot,usable] at allowed
  · have rootValue := other rr (Ne.symm dr)
    simp [hasRoot] at rootValue
    have fieldValue := other ff (Ne.symm df)
    by_cases hasField : field ∈ fields
    · by_cases usable : resident = true ∧ fields.count field = 1
      · simp [packedState,df,hasRoot,dr,hasField,usable.1,usable.2] at allowed
        rcases allowed with ⟨rfl,rfl⟩
        simp [hasField] at fieldValue
        change occupied out field = false ∧ occupied out root = restored
        simpa only [occupied,fieldValue,rootValue] using And.intro (show (some (none : Option Value)).join.isSome = false from rfl) closed
      · simp [packedState,df,hasRoot,dr,hasField,usable] at allowed
    · simp [packedState,df,hasRoot,dr,hasField] at allowed
      rcases allowed with ⟨rfl,rfl⟩
      simp [hasField] at fieldValue
      change occupied out field = resident ∧ occupied out root = restored
      simpa only [occupied,fieldValue,rootValue] using And.intro held closed

/-- Independent projected locals belong to distinct input storage. Neither
    local or root occurs in any other opening with a different root. -/
theorem Plan.separate_other {plan other : Plan} {opens : List Plan} (cert : plan.separate opens field = true) (present : other ∈ opens)
    (distinct : other.root ≠ plan.root) :
    other.root ≠ field ∧ plan.root ∉ other.fields ∧ field ∉ other.fields := by
  simp only [Plan.separate,Bool.and_eq_true] at cert
  have item := List.all_eq_true.mp cert.2 other present
  simpa [distinct,and_assoc] using item

/-- The entire certified suffix returns with the field vacant and the original
    root occupied exactly as the checked return declares. Packs and jumps
    preserve the allocation memory, even when several inputs are repacked. -/
theorem transferTail_returns {p : CheckedProc} {input : Slot}
    (cert : transferTail p input root field pc resident restored budget = true)
    (rr : root < slots.size) (ff : field < slots.size) (apart : root ≠ field)
    (held : slots[field]?.join.isSome = resident) (closed : slots[root]?.join.isSome = restored)
    (actual : Machine.exec program policy fuel ⟨p,pc,slots⟩ [] mem = .ok (.returned tag out,lastMem)) :
    out[field]?.join.isSome = false ∧ out[root]?.join.isSome = p.decl.liveOnExit tag input ∧ lastMem = mem := by
  induction budget generalizing pc resident restored fuel slots with
  | zero => simp [transferTail] at cert
  | succ budget ih =>
    cases fuel with
    | zero => simp [Machine.exec,throw,MonadExceptOf.throw] at actual
    | succ fuel =>
      cases ins : p.code[pc]? with
      | none => simp [transferTail,ins] at cert
      | some instr =>
        cases instr with
        | fault => simp [transferTail,ins] at cert
        | ret ok =>
          simp [transferTail,ins] at cert
          simp [Machine.exec,Machine.advance,ins,bind,Except.bind,pure,Except.pure] at actual
          rcases actual with ⟨⟨rfl,rfl⟩,rfl⟩
          exact ⟨held.trans cert.1,closed.trans cert.2,rfl⟩
        | jump dst =>
          simp only [transferTail,ins] at cert
          simp [Machine.exec,Machine.advance,ins,bind,Except.bind,pure,Except.pure] at actual
          exact ih cert rr ff held closed actual
        | step op yes no =>
          cases op <;> try simp [transferTail,ins] at cert
          case pack dst fields =>
            cases next : packedState root field dst fields resident restored with
            | none => simp [next] at cert
            | some state =>
              obtain ⟨nextHeld,nextClosed⟩ := state
              simp [next] at cert
              cases gathered : fields.mapM (liveAt slots) with
              | error e => simp [Machine.exec,Machine.advance,ins,runOp,gathered,bind,Except.bind,pure,Except.pure] at actual
              | ok values =>
                let frame := (moveArgs slots fields).set! dst (some (.record values))
                have size : frame.size = slots.size := by simp [frame,Array.set!_eq_setIfInBounds,moveArgs_size]
                have step := packed_occupancy slots values rr ff apart held closed next
                have run : Machine.exec program policy fuel ⟨p,yes,frame⟩ [] mem = .ok (.returned tag out,lastMem) := by
                  simpa [Machine.exec,Machine.advance,ins,runOp,gathered,bind,Except.bind,pure,Except.pure,frame,moveArgs] using actual
                exact ih cert (by rw [size]; exact rr) (by rw [size]; exact ff) step.1 step.2 run

end Vive.Values.Native.RecordFields
