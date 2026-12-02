import Vive.Core.ByteInputs
import Vive.Core.RangeReference
import Vive.Core.ReferenceHistory

namespace Vive.Core.ByteInputs
open Reference

/-- A successful byte store may write its shared region. It never rebinds a
    descriptor, including a descriptor of an overlapping read-only window. -/
theorem store_preserves_slots {s : Slots} (executed : runOp policy s m (.byteStore d idx a layout) = .ok out) :
    out.slots = s := by
  obtain ⟨view,_,next⟩ := Result.bind_ok executed
  obtain ⟨v,_,next⟩ := Result.bind_ok next
  obtain ⟨w,_,done⟩ := Result.bind_ok next
  dsimp only at done
  split at done
  · cases done; rfl
  · obtain ⟨_,_,last⟩ := Result.bind_ok done
    obtain ⟨_,_,finish⟩ := Result.bind_ok last
    cases finish; rfl

theorem load_preserves_other {s : Slots} (executed : runOp policy s m (.byteLoad d src idx layout) = .ok out)
    (other : i ≠ d) : out.slots[i]? = s[i]? := by
  obtain ⟨view,_,next⟩ := Result.bind_ok executed
  obtain ⟨v,_,done⟩ := Result.bind_ok next
  dsimp only at done
  split at done <;> cases done
  · rfl
  · simp [Array.set!_eq_setIfInBounds, Ne.symm other]

theorem footprint_preserves {s : Slots} (executed : runOp policy s m op = .ok out)
    (kept : noWrite i out.ok op = true) : out.slots[i]? = s[i]? := by
  cases known : Range.writtenSlots out.ok op with
  | none => simp [noWrite,known] at kept
  | some changed =>
    apply Range.reference_writes executed known i
    simpa [noWrite,known,List.contains_iff_mem] using kept

/-- Every occurrence of the same input as a call actual carries the same
    requirement. This includes two shared read positions using one descriptor. -/
theorem forwarded {plan : Plan} {args : List Nat}
    (kept : retains plan i (.step (.call name types args windows) yes no) = true)
    (actual : (i,j) ∈ args.zipIdx) : contains plan name j = true := by
  change args.zipIdx.all (fun (a,k) => a != i || contains plan name k) = true at kept
  simpa using List.all_eq_true.mp kept (i,j) actual

private theorem restored_at (slots returned : Slots) (pairs : List (Nat × Nat)) (i : Nat) (old : Option Value)
    (valid : i < slots.size) (same : ∀ p ∈ pairs, p.1 = i → returned[p.2]! = old)
    (witness : slots[i]? = some old ∨ ∃ p ∈ pairs, p.1 = i) :
    (pairs.foldl (fun (s : Slots) (j,k) => s.set! j returned[k]!) slots)[i]? = some old := by
  induction pairs generalizing slots with
  | nil => simpa using witness
  | cons p ps ih =>
    rcases p with ⟨j,k⟩
    simp only [List.foldl_cons]
    apply ih
    · simpa [Array.set!_eq_setIfInBounds] using valid
    · intro p hp; exact same p (List.mem_cons_of_mem _ hp)
    · by_cases eq : j = i
      · subst j
        left
        simpa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt valid] using
          congrArg some (same (i,k) (by simp) rfl)
      · rcases witness with present | ⟨p,member,equal⟩
        · left
          simpa [Array.set!_eq_setIfInBounds,eq] using present
        · right
          refine ⟨p,?_,equal⟩
          rcases List.mem_cons.mp member with head | tail
          · exact False.elim (eq (by simpa [head] using equal))
          · exact tail

/-- The actual caller restoration returns the incoming descriptor even when
    more than one shared formal forwards it. Projected windows supply their
    parent descriptor through the reference machine's `restoreParents`. -/
theorem call_restore {saved returned : Slots} {args : List Nat} {i : Nat} {old : Option Value}
    (valid : i < saved.size) (actual : ∃ p ∈ args.zipIdx, p.1 = i)
    (callee : ∀ p ∈ args.zipIdx, p.1 = i → returned[p.2]! = old) :
    (restoreArgs saved args returned)[i]? = some old :=
  restored_at saved returned args.zipIdx i old valid callee (Or.inr actual)

private theorem restored_projection (parents : List (Nat × ByteView)) (s : Slots) (valid : j < s.size)
    (allParents : ∀ v, (j,v) ∈ parents → some (.byteView v) = old)
    (expected : s[j]? = some old ∨ ∃ v, (j,v) ∈ parents) : (restoreParents parents s)[j]? = some old := by
  induction parents generalizing s with
  | nil => simpa [restoreParents] using expected
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    apply ih (s.set! k (some (.byteView v))) (by simpa [Array.set!_eq_setIfInBounds] using valid)
      (fun v member => allParents v (List.mem_cons_of_mem _ member))
    by_cases hit : k = j
    · subst k
      left
      simpa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt valid] using
        congrArg some (allParents v (by simp))
    · rcases expected with oldSlot | ⟨parent,member⟩
      · left; simpa [Array.set!_eq_setIfInBounds,hit] using oldSlot
      · right; exact ⟨parent,(List.mem_cons.mp member).resolve_left (by simp [Ne.symm hit])⟩

theorem restores_input (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (formal : (i,j) ∈ args.zipIdx) (kept : returned[j]? = actual[j]?) :
    (restoreParents parents returned)[j]! = s[i]! := by
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp formal)).1
  have bound : j < actual.size := by rwa [prepare_size prepared]
  have childBound : j < returned.size := by
    rw [Array.getElem?_eq_getElem bound] at kept
    exact (Array.getElem?_eq_some_iff.mp kept).1
  obtain ⟨projected,saved⟩ := prepare_projection prepared formal
  have old : returned[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents := by
    rcases projected with eq | captured
    · left; rw [kept,eq]
    · exact Or.inr captured
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,restored_projection parents returned childBound saved old]
  rfl

theorem restores_formal (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (formal : (i,j) ∈ args.zipIdx) (_child : History p policy callee (entrySlots callee actual) ret returned)
    (kept : returned[j]? = (entrySlots callee actual)[j]?) : (restoreParents parents returned)[j]! = s[i]! := by
  apply restores_input prepared formal
  have bound : j < actual.size := by
    rw [prepare_size prepared]
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp formal)).1
  rw [kept,entrySlots,Array.getElem?_append_left bound]

private theorem admitted_at {proc : CheckedProc} {pc : Nat} (all : proc.code.all (retains plan i) = true)
    (atPc : proc.code[pc]? = some instr) : retains plan i instr = true := by
  obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPc
  simpa [same] using Array.all_eq_true.mp all pc bound

private theorem edge_kept (ok : Bool) (kept : Range.preservesSlot i op = true) :
    noWrite i ok op = true := by
  obtain ⟨changed,known,away⟩ := Range.preservesSlot_on_edge kept ok
  simpa [noWrite,known,List.contains_iff_mem] using away

private theorem ordinary_step {s : Slots} (raw : runOp policy s m op = .ok out)
    (kept : retains plan i (.step op yes no) = true) : out.slots[i]? = s[i]? := by
  cases op <;> first
    | exact footprint_preserves raw (edge_kept out.ok kept)
    | contradiction

theorem history_slot (keep : CheckedProc → Nat → Prop)
    (stable : ∀ {proc i} {pc : Nat} {op yes no s m out}, keep proc i → proc.code[pc]? = some (.step op yes no) →
      runOp policy s m op = .ok out → out.slots[i]? = s[i]?)
    (passedOn : ∀ {proc i} {pc : Nat} {name types} {args : List Nat} {windows yes no j child}, keep proc i →
      proc.code[pc]? = some (.step (.call name types args windows) yes no) → (i,j) ∈ args.zipIdx →
      p.procs.find? (·.decl.name == name) = some child → keep child j)
    (path : History p policy proc start pc s) :
    ∀ i, keep proc i → s[i]? = start[i]? := by
  induction path with
  | entry => intro _ _; rfl
  | jump _ _ prior | windowRefused _ _ _ prior => exact prior
  | @op proc start pc s op yes no m out _ atPc raw prior =>
    intro i all
    exact (stable all atPc raw).trans (prior i all)
  | @call proc start pc s name types args windows yes no actual parents callee ret returned ok
      _ atPc prepared found child _ prior ihChild =>
    intro i all
    apply Eq.trans _ (prior i all)
    by_cases passed : i ∈ args
    · by_cases bound : i < s.size
      · rw [Array.getElem?_eq_getElem bound,← getElem!_pos s i bound]
        obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp passed
        apply call_restore (by simpa [moveArgs_size] using bound) ⟨(i,j),List.mem_zipIdx_iff_getElem?.mpr here,rfl⟩
        rintro ⟨a,j⟩ pair rfl
        exact restores_formal prepared pair child (ihChild j (passedOn all atPc pair found))
      · rw [Array.getElem?_eq_none (Nat.le_of_not_gt bound),Array.getElem?_eq_none]
        simpa [restoreArgs_size,moveArgs_size] using Nat.le_of_not_gt bound
    · exact Range.call_other _ _ _ _ passed

/-- A selected descriptor has the entry value at every reference-machine
    visit. Recursive calls, overlapping shared windows and ordinary refusal
    preserve the descriptor. Earlier writes to its bytes remain visible. -/
theorem preserves_slot (accepted : contains (build p) proc.decl.name i = true)
    (found : p.procs.find? (·.decl.name == proc.decl.name) = some proc)
    (path : History p policy proc start pc slots) : slots[i]? = start[i]? := by
  exact history_slot (fun f j => f.code.all (retains (build p) j) = true)
    (fun all site raw => ordinary_step raw (admitted_at all site))
    (fun all site pair callee => validated p (forwarded (admitted_at all site) pair) callee)
    path i (validated p accepted found)

end Vive.Core.ByteInputs
