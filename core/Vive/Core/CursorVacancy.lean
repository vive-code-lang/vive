import Vive.Core.Optimize.Compaction.Vacancy
import Vive.Core.RangeReference
import Vive.Core.SlotUseReference
import Vive.Core.ReferenceHistory

namespace Vive.Core.CursorVacancy
open Reference

/-- Zero makes no claim. A positive fact identifies an actual live cursor and
    bounds its vacancies from below; it is not just a default projection. -/
def Valid (cursor lower : Nat) (slots : Slots) : Prop :=
  lower ≠ 0 → ∃ cap c, liveAt slots cursor = .ok (.compact cap c) ∧ lower ≤ c.holes

private theorem zero_valid : Valid cursor 0 slots := by simp [Valid]

private theorem weaken (lower : a ≤ b) (valid : Valid cursor b slots) : Valid cursor a slots := by
  intro positive
  have nonzero : b ≠ 0 := by omega
  obtain ⟨cap,c,seen,bound⟩ := valid nonzero
  exact ⟨cap,c,seen,Nat.le_trans lower bound⟩

private theorem seen_valid (seen : liveAt slots cursor = .ok (.compact cap c))
    (bound : lower ≤ c.holes) : Valid cursor lower slots := fun _ => ⟨cap,c,seen,bound⟩

private theorem seen_bound (valid : Valid cursor lower slots)
    (seen : liveAt slots cursor = .ok (.compact cap c)) : lower ≤ c.holes := by
  by_cases empty : lower = 0
  · simp [empty]
  · obtain ⟨cap',c',other,bound⟩ := valid empty
    rw [seen] at other
    cases other
    exact bound

private theorem same_slot (valid : Valid cursor lower before)
    (same : after[cursor]? = before[cursor]?) : Valid cursor lower after := by
  intro positive
  obtain ⟨cap,c,seen,bound⟩ := valid positive
  exact ⟨cap,c,by simpa only [liveAt,same] using seen,bound⟩

private theorem compact_seen
    (read : (do
      let .compact cap state ← liveAt slots cursor | throw "reference: expected compaction cursor"
      pure (cap,state)) = .ok (cap,c)) :
    liveAt slots cursor = .ok (.compact cap c) := by
  obtain ⟨value,seen,shape⟩ := Result.bind_ok read
  cases value <;> simp [pure,Except.pure,throw,Except.error] at shape
  case compact capacity state =>
    obtain ⟨rfl,rfl⟩ := shape
    exact seen

private theorem seen_in_frame (seen : liveAt slots cursor = .ok value) : cursor < slots.size := by
  by_cases inside : cursor < slots.size
  · exact inside
  · simp [liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt inside)] at seen

private theorem preserve_writes {writes : List Nat} (valid : Valid cursor lower before)
    (same : ∀ i, i ∉ writes → after[i]? = before[i]?) :
    Valid cursor (preserve cursor writes lower) after := by
  unfold preserve
  split
  · exact zero_valid
  · exact same_slot valid (same _ ‹_›)

private theorem ordinary (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem op = .ok out) :
    Valid cursor (carry cursor out.ok op lower) out.slots := by
  cases known : Range.writtenSlots out.ok op with
  | some writes => simpa only [carry,known] using preserve_writes valid (Range.reference_writes raw known)
  | none =>
    simp only [carry,known]
    split
    · have unknown : Range.writtenSlots true op = none := by
        cases op <;> simp_all [Range.writtenSlots]
      exact same_slot valid (SlotUse.unlisted_frame unknown ‹_› raw)
    · exact zero_valid

private theorem next_valid (different : cursor ≠ dst) (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem (.compactNext cursor dst) = .ok out) :
    Valid cursor (if out.ok then min cap (lower+1) else lower) out.slots := by
  obtain ⟨⟨capacity,c⟩,read,tail⟩ := Result.bind_ok raw
  change (do
    let .compact cap state ← liveAt slots cursor | throw "reference: expected compaction cursor"
    pure (cap,state)) = .ok (capacity,c) at read
  have seen := compact_seen read
  have inside := seen_in_frame seen
  have bound := seen_bound valid seen
  cases c using Compaction.casesUnread with
  | mk kept holes unread =>
    cases unread with
    | nil =>
      simp [Compaction.next,pure,Except.pure] at tail
      cases tail
      exact valid
    | cons item rest =>
      simp [Compaction.next,pure,Except.pure] at tail
      cases tail
      have updated : liveAt
          ((slots.set! cursor (some (.compact capacity ⟨kept,holes+1,rest⟩))).set! dst (some item)) cursor =
          .ok (.compact capacity ⟨kept,holes+1,rest⟩) := by
        simp [liveAt,Array.set!_eq_setIfInBounds,Ne.symm different,
          Array.getElem?_setIfInBounds_self_of_lt inside]
      exact seen_valid updated (Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_right bound 1))

private theorem keep_effect (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) :
    ∃ after, effect cap cursor out.ok (.compactKeep cursor src) lower = some after ∧
      Valid cursor after out.slots := by
  obtain ⟨⟨capacity,c⟩,read,tail⟩ := Result.bind_ok raw
  change (do
    let .compact cap state ← liveAt slots cursor | throw "reference: expected compaction cursor"
    pure (cap,state)) = .ok (capacity,c) at read
  have seen := compact_seen read
  have inside := seen_in_frame seen
  have bound := seen_bound valid seen
  obtain ⟨item,_,done⟩ := Result.bind_ok tail
  cases c using Compaction.casesUnread with
  | mk kept holes unread =>
    by_cases empty : holes = 0
    · subst holes
      simp [Compaction.keep,pure,Except.pure] at done
      cases done
      have noFact : lower = 0 := by simpa using bound
      exact ⟨0,by simp [effect,noFact],zero_valid⟩
    · simp [Compaction.keep,empty,pure,Except.pure] at done
      cases done
      by_cases alias : src = cursor
      · exact ⟨0,by simp [effect,alias],zero_valid⟩
      · have updated : liveAt
            ((slots.set! cursor (some (.compact capacity ⟨kept.push item,holes-1,unread⟩))).set! src none) cursor =
            .ok (.compact capacity ⟨kept.push item,holes-1,unread⟩) := by
          simp [liveAt,Array.set!_eq_setIfInBounds,alias,
            Array.getElem?_setIfInBounds_self_of_lt inside]
        exact ⟨lower-1,by simp [effect,alias],
          seen_valid updated (Nat.sub_le_sub_right bound 1)⟩

private theorem last_valid (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem (.compactLast dst source) = .ok out) :
    Valid cursor (preserve cursor (if out.ok then [dst] else []) lower) out.slots := by
  obtain ⟨⟨capacity,c⟩,_,done⟩ := Result.bind_ok raw
  cases last : c.kept.back? with
  | none =>
    simp [last,pure,Except.pure] at done
    cases done
    simpa [preserve] using valid
  | some item =>
    simp [last,pure,Except.pure] at done
    cases done
    exact preserve_writes valid (Range.set_other dst _)

private theorem run_effect (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem op = .ok out) :
    ∃ after, effect cap cursor out.ok op lower = some after ∧ Valid cursor after out.slots := by
  cases op <;> try exact ⟨_,rfl,ordinary valid raw⟩
  case compactLast dst source => exact ⟨_,rfl,last_valid valid raw⟩
  case compactKeep c src =>
    by_cases same : c = cursor
    · subst c
      exact keep_effect valid raw
    · exact ⟨_,by simp [effect,same],ordinary valid raw⟩
  case compactNext c dst =>
    by_cases same : c = cursor
    · subst c
      by_cases different : dst ≠ cursor
      · exact ⟨if out.ok then min cap (lower+1) else lower,
          by simp [effect,different],next_valid (cap := cap) (Ne.symm different) valid raw⟩
      · exact ⟨_,by simp [effect,different],ordinary valid raw⟩
    · exact ⟨_,by simp [effect,same],ordinary valid raw⟩

/-- This impossibility is proved from the actual keep operation; the solver
    does not assume its failed self-edge or any other failed edge unreachable. -/
theorem refused_keep_zero (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out)
    (refused : out.ok = false) : lower = 0 := by
  obtain ⟨after,transferred,_⟩ := keep_effect (cap := 1) valid raw
  by_cases empty : lower = 0
  · exact empty
  · simp [effect,refused,empty] at transferred

private theorem step_member (atPC : proc.code[pc]? = some (.step op yes no))
    (transferred : effect (proc.code.size+1) cursor ok op lower = some after) :
    ((if ok then yes else no),after) ∈ advance proc cursor pc lower := by
  cases ok <;> simp [advance,atPC,transferred]

private theorem edge_valid (valid : Valid cursor lower before)
    (edge : Reference.RawStep proc policy pc before dst after) :
    ∃ fact, (dst,fact) ∈ advance proc cursor pc lower ∧ Valid cursor fact after := by
  cases edge with
  | jump atPC => exact ⟨lower,by simp [advance,atPC],valid⟩
  | op atPC raw =>
    obtain ⟨fact,transferred,good⟩ := run_effect valid raw
    exact ⟨fact,step_member atPC transferred,good⟩
  | windowRefused atPC =>
    exact ⟨_,step_member (ok := false) (cursor := cursor) (lower := lower) atPC rfl,
      preserve_writes valid (fun _ _ => rfl)⟩
  | call atPC ok returned =>
    exact ⟨_,step_member (ok := ok) (cursor := cursor) (lower := lower) atPC rfl,
      preserve_writes valid (Range.call_other _ _ _)⟩

private theorem Certificate.positive (cert : Certificate proc) {cursor : Nat}
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc slots)
    (hit : cert.admits pc cursor = true) :
    ∃ cap c, liveAt slots cursor = .ok (.compact cap c) ∧ 0 < c.holes := by
  obtain ⟨lower,found,valid⟩ := Analysis.facts_on_visit (meaning := Valid cert.cursor)
    cert.closed zero_valid
    (fun merged good => by
      have same := beq_iff_eq.mp merged
      apply weaken (b := _) _ good
      omega)
    (fun good edge => edge_valid good edge) trace
  change (cert.table[pc]?).join = some lower at found
  obtain ⟨same,positive⟩ := Bool.and_eq_true_iff.mp hit
  have sameCursor : cursor = cert.cursor := beq_iff_eq.mp same
  simp only [found,Option.any_some,decide_eq_true_eq] at positive
  obtain ⟨cap,c,seen,bound⟩ := valid (Nat.ne_of_gt positive)
  exact ⟨cap,c,by simpa only [sameCursor] using seen,by omega⟩

theorem Certificate.on_history (cert : Certificate proc) {cursor : Nat}
    (path : History p policy proc start pc slots) (hit : cert.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨cap,c,seen,positive⟩ := cert.positive path.toRaw hit
  have valid : Valid cursor 1 slots := seen_valid seen (by omega)
  cases ok : out.ok
  · have impossible := refused_keep_zero valid raw ok
    contradiction
  · rfl

theorem Certificate.on_prefix (cert : Certificate proc) {cursor : Nat}
    (reach : Reachable p policy root args initial proc pc slots)
    (hit : cert.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨start,path⟩ := reach.history
  exact cert.on_history path hit raw

theorem Plan.on_history (plan : Plan proc) {cursor : Nat}
    (path : History p policy proc start pc slots) (hit : plan.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨cert,_,admitted⟩ := List.any_eq_true.mp hit
  exact cert.on_history path admitted raw

theorem Plan.on_prefix (plan : Plan proc) {cursor : Nat}
    (reach : Reachable p policy root args initial proc pc slots)
    (hit : plan.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨cert,_,admitted⟩ := List.any_eq_true.mp hit
  exact cert.on_prefix reach admitted raw

end Vive.Core.CursorVacancy
