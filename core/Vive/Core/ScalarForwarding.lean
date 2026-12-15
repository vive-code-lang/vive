import Vive.Core.Reference.Provider.History
import Vive.Core.WordInputs
import Vive.Core.ScalarInputs.Plan
import Vive.Core.ScalarInputs.Preservation
import Vive.Core.SlotUseReference
import Vive.Core.Reference.Preparation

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
  case joinStart => cases raw; exact fun _ _ => rfl
  case init dst capacity | sinit dst capacity =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    dsimp only at done
    split at done <;> cases done <;> cases known
    · exact fun _ _ => rfl
    · exact Range.set_other dst _
  case borrow dst source path =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done; cases known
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
  case equal | compareKeys | hash | relateRefs | protocol => cases raw

/-- The caller's saved byte descriptor replaces the narrowed child on
    either return edge, independently of the callee's final formal. -/
theorem restored_parent (returned : Slots) (others : List (Nat × ByteView)) (position : Nat)
    (parent : ByteView) (inside : position < returned.size)
    (last : ∀ pair ∈ others, pair.1 ≠ position) :
    (restoreParents ((position,parent) :: others) returned)[position]? = some (some (.byteView parent)) := by
  change (restoreParents others (returned.set! position (some (.byteView parent))))[position]? = _
  rw [Reference.restoreParents_other _ _ last]
  simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside]

theorem restore_projection (proj : Option Value → α) (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (same : ∀ j, (i,j) ∈ args.zipIdx → windows.any (·.position == j) = false ∧
      (returned[j]?).map proj = ((entrySlots callee values)[j]?).map proj) :
    ((restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]?).map proj = (s[i]?).map proj := by
  apply Range.restore_observation proj
  intro j pair
  obtain ⟨none,kept⟩ := same j pair
  have plain : ∀ w ∈ windows, w.position ≠ j := by
    intro w member equal
    have present : windows.any (·.position == j) = true :=
      List.any_eq_true.mpr ⟨w,member,by simp [equal]⟩
    rw [none] at present
    contradiction
  have outside := (prepare_plain prepared plain).2
  rw [prepare_entry prepared plain (List.mem_zipIdx_iff_getElem?.mp pair)] at kept
  change (returned[j]?).map proj = some (proj s[i]!) at kept
  obtain ⟨v,read,eq⟩ := Option.map_eq_some'.mp kept
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Reference.restoreParents_other _ _ outside,read]
  exact eq

theorem restore_plain (prepared : prepareCall s args windows = .ok (some (values,parents)))
    (same : ∀ j, (i,j) ∈ args.zipIdx → windows.any (·.position == j) = false ∧
      returned[j]? = (entrySlots callee values)[j]?) :
    (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  simpa using restore_projection (i := i) (callee := callee) (returned := returned) id prepared (by simpa using same)

private theorem permitted_at {proc : CheckedProc} {pc : Nat} (all : proc.code.all (permits proc.decl formals i) = true)
    (atPC : proc.code[pc]? = some instr) : permits proc.decl formals i instr :=
  Array.all_eq_true'.mp all _ (Array.mem_of_getElem? atPC)

theorem forwarded {fs : List Formal}
    (ok : permitsWith test fs.contains i (.step (.call name ts args ws) y n))
    (arg : (i,j) ∈ args.zipIdx) :
    (name,j) ∈ fs ∧ ws.any (·.position == j) = false := by
  simpa using List.all_eq_true.mp ok _ arg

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

theorem scheduled_keeps (obs : Provider.Observed d op s ok out) (kept : formalKeeps d i op) :
    out[i]? = s[i]? := by
  cases obs <;> first | rfl | contradiction | skip
  case received =>
    exact Range.set_other _ _ _ (by simpa [formalKeeps,primitiveKeeps,written] using kept)
  case cleared =>
    change ValueInputs.retained d i = true at kept
    apply Range.moved_other
    simp [ValueInputs.mem_cleanup,kept,ValueInputs.clears]
    cases d.slots[i]? <;> rfl
  all_goals
    apply Range.set_other
    simp [formalKeeps,bankKeeps] at kept
    simp [kept]

theorem scheduled_writes (obs : Provider.Observed d op s ok out) (known : written ok op = some ds)
    (i : Nat) (outside : i ∉ ds) : out[i]? = s[i]? := by
  apply scheduled_keeps obs
  cases obs <;> first | contradiction | simp_all [formalKeeps,primitiveKeeps,written]

/-- The closed graph discharges each ordinary body. An opaque provider
    must return its retained operands in place. -/
theorem forwarded_slot {p : Checked} {fs : List Formal} {supply : Provider.Supply}
    (body : ∀ {n i q}, (n,i) ∈ fs → p.procs.find? (·.decl.name == n) = some q → q.code.all (permits q.decl fs i))
    (external : ∀ {n i q leaf args ok ret}, (n,i) ∈ fs → p.procs.find? (·.decl.name == n) = some q →
      q.decl.nativeLeaf = some leaf → supply q.decl args ok ret → i < args.size → ret[i]? = (entrySlots q args)[i]?)
    (path : Provider.History p policy supply proc start pc s) :
    ∀ i, proc.code.all (permits proc.decl fs i) = true → s[i]? = start[i]? := by
  induction path with
  | entry => intro _ _; rfl
  | jump _ _ prior | denied _ _ _ prior | windowRefused _ _ _ prior => exact prior
  | @op proc start pc s op yes no m out _ site raw prior =>
    intro i row
    have permit := permitted_at row site
    have rule : primitiveKeeps i op := by cases op <;> first | exact permit | cases raw
    exact (primitive_keeps raw rule).trans (prior i row)
  | @scheduled proc _ _ _ op _ _ _ _ _ site ran prior =>
    intro i row
    have permit := permitted_at row site
    have rule : formalKeeps proc.decl i op := by cases ran <;> exact permit
    exact (scheduled_keeps ran rule).trans (prior i row)
  | call _ site prep hit _ _ prior child =>
    intro i row
    apply Eq.trans _ (prior i row)
    apply restore_plain prep
    intro j pair
    obtain ⟨member,plain⟩ := forwarded (permitted_at row site) pair
    exact ⟨plain,child j (body member hit)⟩
  | native _ site prep hit leaf answer prior =>
    intro i row
    apply Eq.trans _ (prior i row)
    apply restore_plain prep
    intro j pair
    obtain ⟨member,plain⟩ := forwarded (permitted_at row site) pair
    have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)).1
    exact ⟨plain,external member hit leaf answer (by rwa [prepare_size prep])⟩

private theorem plan_slot {p : Checked} {fs : List Formal} (closed : fs.all (validates p fs) = true)
    (member : (n,i) ∈ fs) (found : p.procs.find? (·.decl.name == n) = some proc)
    (path : History p policy proc start pc s) : s[i]? = start[i]? :=
  forwarded_slot (supply := fun _ _ _ _ => False) (fun mem hit => (approved closed mem hit).2) (by simp)
    (Provider.History.lift path) i (approved closed member found).2

theorem planFormal_slot (found : p.procs.find? (·.decl.name == name) = some proc)
    (member : (name,i) ∈ planFormals (buildPlan p)) (path : History p policy proc start pc s) :
    s[i]? = start[i]? :=
  plan_slot (buildPlan_closed p) member found path

/-- Literal and repeated actuals retain their value and occupancy at every
    reference-machine visit, including calls that return on the error edge. -/
theorem preserves_slot (found : p.procs.find? (·.decl.name == name) = some proc)
    (accepted : preserves p proc i = true) (path : History p policy proc start pc s) :
    s[i]? = start[i]? := by
  have named := List.find?_some (p := fun q : CheckedProc => q.decl.name == name) found
  have resolved : proc.decl.name = name := beq_iff_eq.mp named
  subst name
  rcases Bool.or_eq_true_iff.mp accepted with leaf | forwarded
  · exact WordInputs.readOnly_reference_slot (Bool.and_eq_true_iff.mp leaf).2 path.toRaw
  · let formals := forwardingPlan p (proc.decl.name,i)
    change (formals.contains (proc.decl.name,i) && formals.all (validates p formals)) = true at forwarded
    obtain ⟨member,closed⟩ := Bool.and_eq_true_iff.mp forwarded
    exact plan_slot closed (List.contains_iff_mem.mp member) found path

/-- Omitting a certified formal's writeback preserves its value and occupancy on either ordinary exit. -/
theorem retainsFormal_slot (found : p.procs.find? (·.decl.name == name) = some proc)
    (retained : retainsFormal p proc i = true) (path : History p policy proc start pc s) :
    s[i]? = start[i]? := by
  rcases Bool.or_eq_true_iff.mp retained with localKept | forwarded
  · exact WordInputs.reference_kept (Bool.and_eq_true_iff.mp localKept).2 path.toRaw
  · exact preserves_slot found (Bool.and_eq_true_iff.mp forwarded).2 path

end Vive.Core.ScalarInputs
