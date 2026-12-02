import Vive.Core.ReferenceFacts
import Vive.Core.Optimize.FixedGroups
import Vive.Core.WordUpdateBounds
import Vive.Core.RangeReference
import Vive.Core.StripLoopBounds

namespace Vive.Core.FixedGroups

open Reference

variable {control : Nat}

/-- At group j, a field within its stride fits the established extent. -/
theorem field_fits (j count stride phase width extent : Nat) (inside : j < count)
    (field : phase + width ≤ stride) (bounded : count * stride ≤ extent) :
    j * stride + phase + width ≤ extent := by
  have lap := Nat.mul_le_mul_right stride (show j + 1 ≤ count from inside)
  simp only [Nat.add_mul, Nat.one_mul] at lap
  omega

theorem word_address (j count stride phase width extent : Nat) (inside : j < count)
    (field : phase + width ≤ stride) (bounded : count * stride ≤ extent)
    (representable : extent < 2^64) :
    (UInt64.ofNat phase + UInt64.ofNat j * UInt64.ofNat stride).toNat = j*stride+phase := by
  have enough := field_fits j count stride phase width extent inside field bounded
  have fits : phase + j*stride < 2^64 := by omega
  simpa [Nat.add_comm] using StripLoop.word_index fits

theorem quotient_extent (count stride len : Nat) (fits : count ≤ len / stride) :
    count * stride ≤ len :=
  Nat.le_trans (Nat.mul_le_mul_right stride fits) (Nat.div_mul_le_self len stride)

private theorem word_index_present {s : Slots} (read : readArg s (.reg i) = .ok w) : i < s.size := by
  by_cases inside : i < s.size
  · exact inside
  have absent : s[i]? = none := by simp [getElem?_eq_none_iff, Nat.le_of_not_gt inside]
  simp [readArg,liveAt,absent,bind,Except.bind,pure,Except.pure] at read

private theorem word_after_set {s : Slots} (inside : i < s.size) :
    readArg (s.set! i (some (.word w))) (.reg i) = .ok w := by
  simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside,
    bind,Except.bind,pure,Except.pure]

/-- The selected delta is exactly what the actual Reference operation does,
    including operations that leave this slot alone on their refusal edge. -/
theorem Change.run_word (effect : Change i op out.ok delta)
    (read : readArg s (.reg i) = .ok x) (raw : runOp policy s m op = .ok out) :
    readArg out.slots (.reg i) = .ok (x + delta) := by
  cases effect with
  | update matched =>
    rw [matched.runOp_eq] at raw
    have literal : readArg s (.lit delta) = .ok delta := rfl
    simp [runOp,read,literal,IR.Bin.eval,bind,Except.bind,pure,Except.pure] at raw
    cases raw
    exact word_after_set (word_index_present read)
  | unchanged known apart =>
    have same := Range.reference_writes raw known i apart
    simpa [readArg_reg_congr same] using read

/-- Ordinary call writeback can only change its actual argument slots. -/
theorem Change.call_word (effect : Change i (.call name tys args windows) ok delta)
    (read : readArg s (.reg i) = .ok x) :
    readArg (restoreArgs (moveArgs s args) args returned) (.reg i) = .ok (x + delta) := by
  cases effect with
  | update matched => cases matched
  | unchanged known apart =>
    simp [Range.writtenSlots] at known
    have outside : i ∉ args := by rw [known]; exact apart
    rw [readArg_reg_congr (Range.call_other s returned args i outside)]
    simpa using read


private theorem Describes.at_jump (h : Describes proc pc slot ok target delta)
    (hit : proc.code[pc]? = some (.jump dst)) : target = dst ∧ delta = 0 := by
  cases h with
  | jump atPC => rw [hit] at atPC; cases atPC; exact ⟨rfl,rfl⟩
  | step atPC _ => rw [hit] at atPC; cases atPC

private theorem Describes.at_step (h : Describes proc pc slot ok target delta)
    (hit : proc.code[pc]? = some (.step op yes no)) :
    target = (if ok then yes else no) ∧ Change slot op ok delta := by
  cases h with
  | jump atPC => rw [hit] at atPC; cases atPC
  | step atPC change => rw [hit] at atPC; cases atPC; exact ⟨rfl,change⟩

private theorem Change.no_event (h : Change i op ok delta) (raw : Provider.Observed dec op s ok t) : False := by
  cases h with
  | update matched => cases raw <;> cases matched
  | unchanged _ _ => cases raw <;> contradiction

private theorem Change.deny_delta (h : Change i op ok delta) (why : MayDeny op) : delta = 0 := by
  cases h with
  | update matched => cases why <;> cases matched
  | unchanged _ _ => rfl

private theorem Change.call_delta (h : Change i (.call name tys args windows) ok delta) : delta = 0 := by
  cases h with
  | update matched => cases matched
  | unchanged _ _ => rfl

private theorem untouched_step (atPC : proc.code[pc]? = some (.step op yes no))
    (clear : untouched proc pc i ok = true) : ∃ written, Range.writtenSlots ok op = some written ∧ i ∉ written := by
  cases h : Range.writtenSlots ok op with
  | none => simp [untouched,atPC,h] at clear
  | some written => exact ⟨written,rfl,by simpa [untouched,atPC,h,List.contains_iff_mem] using clear⟩

/-- Both cursors use the actual outcome of this machine transition, even when
    success and refusal have the same program counter. -/
theorem raw_edge (raw : Reference.RawStep proc policy pc s dst t) :
    ∃ ok : Bool, (dst,ok) ∈ targets proc pc ∧ (∀ i, untouched proc pc i ok = true → t[i]? = s[i]?) ∧
      ∀ {i x}, readArg s (.reg i) = .ok x → ∀ e : Edge proc pc i ok,
      e.target = dst ∧ readArg t (.reg i) = .ok (x + e.delta) := by
  cases raw with
  | jump atPC =>
    refine ⟨true,by simp [targets,atPC],fun _ _ => rfl,fun read e => ?_⟩
    obtain ⟨target,zero⟩ := e.source.at_jump atPC
    exact ⟨target,by simpa [zero] using read⟩
  | @op m op out yes no atPC exec =>
    refine ⟨out.ok,by cases h : out.ok <;> simp [targets,atPC,h],?_,fun read e => ?_⟩
    · intro i clear
      obtain ⟨_,known,apart⟩ := untouched_step atPC clear
      exact Range.reference_writes exec known i apart
    obtain ⟨target,change⟩ := e.source.at_step atPC
    exact ⟨target,change.run_word read exec⟩
  | @scheduled _ _ _ ok _ atPC event =>
    refine ⟨ok,by cases ok <;> simp [targets,atPC],?_,fun _ e => ?_⟩
    · intro i clear
      obtain ⟨_,known,_⟩ := untouched_step atPC clear
      cases event <;> contradiction
    exact ((e.source.at_step atPC).2.no_event event).elim
  | denied atPC why =>
    refine ⟨false,by simp [targets,atPC],fun _ _ => rfl,fun read e => ?_⟩
    obtain ⟨target,change⟩ := e.source.at_step atPC
    exact ⟨target,by simpa [change.deny_delta why] using read⟩
  | windowRefused atPC =>
    refine ⟨false,by simp [targets,atPC],fun _ _ => rfl,fun read e => ?_⟩
    obtain ⟨target,change⟩ := e.source.at_step atPC
    exact ⟨target,by simpa [change.call_delta] using read⟩
  | call atPC ok returned =>
    refine ⟨ok,by cases ok <;> simp [targets,atPC],?_,fun read e => ?_⟩
    · intro i clear
      obtain ⟨written,known,apart⟩ := untouched_step atPC clear
      simp [Range.writtenSlots] at known
      apply Range.call_other
      rw [known]
      exact apart
    obtain ⟨target,change⟩ := e.source.at_step atPC
    exact ⟨target,change.call_word read⟩

private theorem Lap.agrees_at (lap : Lap proc head finish slot) (after : head < pc) (before : pc < finish)
    (phaseAt : (lap.phases[pc]?).join = some phase) (edge : pair ∈ targets proc pc) :
    agrees proc head finish slot lap.stride lap.phases pc phase pair = true := by
  have membership : pc ∈ List.range' (head+1) (finish-(head+1)) := by
    apply List.mem_range'_1.mpr
    omega
  have allPC := List.all_eq_true.mp lap.checked pc membership
  simp only [phaseAt, Option.map_some, Option.getD_some] at allPC
  exact List.all_eq_true.mp allPC pair edge

/-- A body edge continues at its inferred offset or returns to the header
    having advanced one full stride. The equality is modular, as in Core. -/
theorem Lap.body_step (lap : Lap proc head finish slot) (after : head < pc) (before : pc < finish)
    (phaseAt : (lap.phases[pc]?).join = some phase)
    (read : readArg s (.reg slot) = .ok (UInt64.ofNat (base+phase)))
    (raw : Reference.RawStep proc policy pc s dst t) (continues : dst = head ∨ head < dst ∧ dst < finish) :
    ∃ next, readArg t (.reg slot) = .ok (UInt64.ofNat (base+next)) ∧
      (if dst = head then next = lap.stride else (lap.phases[dst]?).join = some next) := by
  obtain ⟨ok,member,_,effect⟩ := raw_edge raw
  have valid := lap.agrees_at after before phaseAt member
  have continuing : (dst == head || inside head finish dst) = true := by
    rcases continues with same | ⟨lower,upper⟩
    · simp [same]
    · simp [inside,lower,upper]
  simp only [agrees,continuing,if_true] at valid
  cases h : edge? proc pc slot ok with
  | none => simp [h] at valid
  | some e =>
    simp only [h,Option.any] at valid
    have checked := (Bool.and_eq_true_iff.mp valid).2
    refine ⟨phase + e.delta.toNat,?_,?_⟩
    · simpa [← Nat.add_assoc] using (effect read e).2
    · by_cases same : dst = head
      · simpa [same] using checked
      · simp [same] at checked ⊢
        exact checked.2

theorem stable_step (frame : stable proc head finish slot = true) (after : head < pc) (before : pc < finish)
    (raw : Reference.RawStep proc policy pc s dst t) (continues : dst = head ∨ head < dst ∧ dst < finish) :
    t[slot]? = s[slot]? := by
  obtain ⟨ok,member,framed,_⟩ := raw_edge raw
  have membership : pc ∈ List.range' (head+1) (finish-(head+1)) := by apply List.mem_range'_1.mpr; omega
  have valid := List.all_eq_true.mp (List.all_eq_true.mp frame pc membership) (dst,ok) member
  apply framed
  rcases continues with same | ⟨lower,upper⟩
  · simpa [same] using valid
  · simpa [inside,lower,upper] using valid

/-- The header's successful comparison preserves the frame and exposes the
    actual unsigned word inequality used to decide the branch. -/
theorem header_step (atPC : proc.code[head]? = some (.step (.cmp .lt (.reg control) bound) (head+1) finish))
    (controlAt : readArg s (.reg control) = .ok x) (stopAt : readArg s bound = .ok y)
    (raw : Reference.RawStep proc policy head s dst t) (inLoop : dst = head ∨ head < dst ∧ dst < finish)
    (nonempty : head+1 < finish) : dst = head+1 ∧ t = s ∧ x.toNat < y.toNat := by
  cases raw with
  | jump hit => rw [atPC] at hit; cases hit
  | scheduled hit why | denied hit why => rw [atPC] at hit; cases hit; cases why
  | windowRefused hit => rw [atPC] at hit; cases hit
  | call hit _ _ => rw [atPC] at hit; cases hit
  | op hit ran =>
    rw [atPC] at hit
    cases hit
    simp [runOp,controlAt,stopAt,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    by_cases lt : x < y
    · simp [IR.Cmp.eval,lt,UInt64.lt_iff_toNat_lt.mp lt]
    · simp [IR.Cmp.eval,lt] at inLoop
      omega

def Lap.Aligned (lap : Lap proc head finish slot) (pc : Nat) (s : Slots) (j : Nat) : Prop :=
  ∃ phase, (if pc = head then some 0 else (lap.phases[pc]?).join) = some phase ∧
    readArg s (.reg slot) = .ok (UInt64.ofNat (j*lap.stride+phase))

private theorem Lap.aligned_header (lap : Lap proc head finish slot) :
    lap.Aligned head s j ↔ readArg s (.reg slot) = .ok (UInt64.ofNat (j*lap.stride)) := by
  simp [Lap.Aligned]

private theorem Lap.aligned_first (lap : Lap proc head finish slot) :
    lap.Aligned (head+1) s j ↔ readArg s (.reg slot) = .ok (UInt64.ofNat (j*lap.stride)) := by
  unfold Lap.Aligned
  rw [if_neg (show head+1 ≠ head by omega),lap.first]
  simp

theorem Lap.next_aligned (lap : Lap proc head finish slot) (after : head < pc) (before : pc < finish)
    (aligned : lap.Aligned pc s j) (raw : Reference.RawStep proc policy pc s dst t)
    (continues : dst = head ∨ head < dst ∧ dst < finish) :
    lap.Aligned dst t (if dst = head then j+1 else j) := by
  obtain ⟨phase,atPC,read⟩ := aligned
  rw [if_neg (Nat.ne_of_gt after)] at atPC
  obtain ⟨next,updated,atDst⟩ := lap.body_step after before atPC read raw continues
  by_cases latch : dst = head
  · subst dst
    have stepIs : next = lap.stride := by simpa using atDst
    rw [stepIs] at updated
    simp only [if_pos rfl]
    apply lap.aligned_header.mpr
    simpa [Nat.add_mul] using updated
  · simp only [if_neg latch] at atDst ⊢
    exact ⟨next,by simpa [latch] using atDst,updated⟩

structure FieldLoop (proc : CheckedProc) (head finish control stop index view : Nat) where
  header : proc.code[head]? = some (.step (.cmp .lt (.reg control) (.reg stop)) (head+1) finish)
  room : head+1 < finish
  counter : Lap proc head finish control
  address : Lap proc head finish index
  stopFrame : stable proc head finish stop = true
  viewFrame : stable proc head finish view = true

/-- An arbitrary number of actual transitions from first entry to an in-loop
    visit. Calls and both outcomes are the ones in the Reference machine. -/
inductive Walk (proc : CheckedProc) (policy : RunPolicy) (head finish : Nat) (entry : Slots) :
    Nat → Slots → Prop where
  | start : Walk proc policy head finish entry head entry
  | next : Walk proc policy head finish entry pc s → Reference.RawStep proc policy pc s dst t →
      (dst = head ∨ head < dst ∧ dst < finish) → Walk proc policy head finish entry dst t

theorem Walk.region (walk : Walk proc policy head finish entry pc s) : pc = head ∨ head < pc ∧ pc < finish := by
  cases walk with
  | start => exact Or.inl rfl
  | next _ _ inRegion => exact inRegion

structure FieldLoop.Facts (loop : FieldLoop proc head finish control stop index view)
    (count j pc : Nat) (s : Slots) : Prop where
  within : j ≤ count
  entered : pc ≠ head → j < count
  limit : readArg s (.reg stop) = .ok (UInt64.ofNat (count*loop.counter.stride))
  space : count*loop.address.stride ≤ Range.extent s view
  controlAt : loop.counter.Aligned pc s j
  indexAt : loop.address.Aligned pc s j

theorem FieldLoop.walk_facts (loop : FieldLoop proc head finish control stop index view)
    (initial : loop.Facts count 0 head entry) (representable : count*loop.counter.stride < 2^64)
    (walk : Walk proc policy head finish entry pc s) : ∃ j, loop.Facts count j pc s := by
  induction walk with
  | start => exact ⟨0,initial⟩
  | @next pc s dst t prior raw inRegion ih =>
    obtain ⟨j,facts⟩ := ih
    rcases prior.region with atHead | ⟨after,before⟩
    · subst pc
      obtain ⟨rfl,rfl,less⟩ := header_step loop.header (loop.counter.aligned_header.mp facts.controlAt)
        facts.limit raw inRegion loop.room
      have fits := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right loop.counter.stride facts.within) representable
      rw [UInt64.toNat_ofNat_of_lt' fits,UInt64.toNat_ofNat_of_lt' representable] at less
      have entered : j < count := by
        by_cases reached : count ≤ j
        · exact False.elim ((Nat.not_lt_of_ge (Nat.mul_le_mul_right _ reached)) less)
        · omega
      exact ⟨j,⟨facts.within,fun _ => entered,facts.limit,facts.space,
        loop.counter.aligned_first.mpr (loop.counter.aligned_header.mp facts.controlAt),
        loop.address.aligned_first.mpr (loop.address.aligned_header.mp facts.indexAt)⟩⟩
    · have unchanged := stable_step loop.stopFrame after before raw inRegion
      have capacity := stable_step loop.viewFrame after before raw inRegion
      have entered := facts.entered (Nat.ne_of_gt after)
      refine ⟨if dst = head then j+1 else j,⟨?_,?_,?_,?_,?_,?_⟩⟩
      · split <;> omega
      · intro interior
        simpa [interior] using entered
      · simpa [readArg_reg_congr unchanged] using facts.limit
      · simpa [Range.extent_eq capacity] using facts.space
      · exact loop.counter.next_aligned after before facts.controlAt raw inRegion
      · exact loop.address.next_aligned after before facts.indexAt raw inRegion

theorem FieldLoop.in_bounds (loop : FieldLoop proc head finish control stop index view)
    (initial : loop.Facts count 0 head entry) (controlFits : count*loop.counter.stride < 2^64)
    (addressFits : count*loop.address.stride < 2^64) (walk : Walk proc policy head finish entry pc s)
    (interior : pc ≠ head) (site : (loop.address.phases[pc]?).join = some phase)
    (field : phase + width ≤ loop.address.stride) (indexAt : readArg s (.reg index) = .ok value) :
    value.toNat + width ≤ Range.extent s view := by
  obtain ⟨j,facts⟩ := loop.walk_facts initial controlFits walk
  obtain ⟨offset,known,read⟩ := facts.indexAt
  rw [if_neg interior,site] at known
  cases known
  rw [indexAt] at read
  cases read
  have below := field_fits j count loop.address.stride phase width _ (facts.entered interior) field (Nat.le_refl _)
  rw [UInt64.toNat_ofNat_of_lt' (show j*loop.address.stride+phase < 2^64 by omega)]
  exact Nat.le_trans below facts.space

end Vive.Core.FixedGroups
