-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.Optimize.Compaction.Vacancy
import Vive.Core.CallFrame
import Vive.Core.CallFrameProof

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

private theorem carried (valid : Valid cursor lower before)
    (same : CallFrame.keeps frames cursor ok op = true → after[cursor]? = before[cursor]?) :
    Valid cursor (carry cursor ok op lower frames) after := by
  unfold carry
  split
  · exact same_slot valid (same ‹_›)
  · exact zero_valid

private theorem ordinary (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem op = .ok out) :
    Valid cursor (carry cursor out.ok op lower frames) out.slots :=
  carried valid (CallFrame.primitive_frame raw)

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
    ∃ after, effect cap cursor out.ok (.compactKeep cursor src) lower frames = some after ∧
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
    ∃ after, effect cap cursor out.ok op lower frames = some after ∧ Valid cursor after out.slots := by
  cases op <;> try exact ⟨_,rfl,ordinary (frames := frames) valid raw⟩
  case compactLast dst source => exact ⟨_,rfl,last_valid valid raw⟩
  case compactKeep c src =>
    by_cases same : c = cursor
    · subst c
      exact keep_effect valid raw
    · exact ⟨_,by simp [effect,same],ordinary (frames := frames) valid raw⟩
  case compactNext c dst =>
    by_cases same : c = cursor
    · subst c
      by_cases different : dst ≠ cursor
      · exact ⟨if out.ok then min cap (lower+1) else lower,
          by simp [effect,different],next_valid (cap := cap) (Ne.symm different) valid raw⟩
      · exact ⟨_,by simp [effect,different],ordinary (frames := frames) valid raw⟩
    · exact ⟨_,by simp [effect,same],ordinary (frames := frames) valid raw⟩

/-- This impossibility is proved from the actual keep operation; the solver
    does not assume its failed self-edge or any other failed edge unreachable. -/
theorem refused_keep_zero (valid : Valid cursor lower slots)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out)
    (refused : out.ok = false) : lower = 0 := by
  obtain ⟨after,transferred,_⟩ := keep_effect (cap := 1) (frames := {}) valid raw
  by_cases empty : lower = 0
  · exact empty
  · simp [effect,refused,empty] at transferred

private theorem step_member (atPC : proc.code[pc]? = some (.step op yes no))
    (transferred : effect (proc.code.size+1) cursor ok op lower frames = some after) :
    ((if ok then yes else no),after) ∈ advance proc frames cursor pc lower := by
  cases ok <;> simp [advance,atPC,transferred]

private theorem edge_valid (valid : Valid cursor lower before)
    (edge : CallFrame.Step frames proc policy pc before dst after) :
    ∃ fact, (dst,fact) ∈ advance proc frames cursor pc lower ∧ Valid cursor fact after := by
  cases edge with
  | jump atPC => exact ⟨lower,by simp [advance,atPC],valid⟩
  | op atPC raw =>
    obtain ⟨fact,transferred,good⟩ := run_effect valid raw
    exact ⟨fact,step_member atPC transferred,good⟩
  | denied atPC reason =>
    rename_i op yes
    exact ⟨carry cursor false op lower frames,step_member (ok := false) (cursor := cursor) (lower := lower) atPC (by cases reason <;> rfl),
      carried valid (fun _ => rfl)⟩
  | scheduled atPC obs =>
    exact ⟨_,step_member (cursor := cursor) (lower := lower) atPC (by cases obs <;> rfl),
      carried valid (CallFrame.scheduled_frame obs)⟩
  | call atPC ok same =>
    exact ⟨_,step_member (ok := ok) (cursor := cursor) (lower := lower) atPC rfl,
      carried valid (same cursor)⟩

private theorem Certificate.positive (cert : Certificate proc frames) {cursor : Nat}
    (trace : Analysis.Visit (CallFrame.Step frames proc policy) start pc slots)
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

theorem Certificate.on_supplied (cert : Certificate proc frames) (validated : CallFrame.validates p frames = true) {cursor : Nat}
    (path : Provider.History p policy grant proc start pc slots) (hit : cert.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨cap,c,seen,positive⟩ := cert.positive (CallFrame.suppliedVisit validated path) hit
  have valid : Valid cursor 1 slots := seen_valid seen (by omega)
  cases ok : out.ok
  · have impossible := refused_keep_zero valid raw ok
    contradiction
  · rfl

theorem Certificate.on_history (cert : Certificate proc frames) (validated : CallFrame.validates p frames = true) {cursor : Nat}
    (path : History p policy proc start pc slots) (hit : cert.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true :=
  cert.on_supplied validated (Provider.History.lift (supplied := fun _ _ _ _ => False) path) hit raw

theorem Plan.on_supplied (plan : Plan proc) (validated : CallFrame.validates p plan.frames = true)
    (path : Provider.History p policy grant proc start pc slots) (hit : plan.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨cert,_,admitted⟩ := List.any_eq_true.mp hit
  exact cert.on_supplied validated path admitted raw

theorem Certificate.on_prefix (cert : Certificate proc frames) (validated : CallFrame.validates p frames = true) {cursor : Nat}
    (reach : Reachable p policy root args initial proc pc slots)
    (hit : cert.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨start,path⟩ := reach.history
  exact cert.on_history validated path hit raw

theorem Plan.on_history (plan : Plan proc) (validated : CallFrame.validates p plan.frames = true) {cursor : Nat}
    (path : History p policy proc start pc slots) (hit : plan.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨cert,_,admitted⟩ := List.any_eq_true.mp hit
  exact cert.on_history validated path admitted raw

theorem Plan.on_prefix (plan : Plan proc) (validated : CallFrame.validates p plan.frames = true) {cursor : Nat}
    (reach : Reachable p policy root args initial proc pc slots)
    (hit : plan.admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true := by
  obtain ⟨cert,_,admitted⟩ := List.any_eq_true.mp hit
  exact cert.on_prefix validated reach admitted raw

theorem selected_on_prefix (reach : Reachable p policy root args initial proc pc slots)
    (hit : (select proc p).admits pc cursor = true)
    (raw : runOp policy slots mem (.compactKeep cursor src) = .ok out) : out.ok = true :=
  (select proc p).on_prefix (CallFrame.inferredFrom_valid p _) reach hit raw

end Vive.Core.CursorVacancy
