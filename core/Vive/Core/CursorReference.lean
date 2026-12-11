import Vive.Analysis.Flow
import Vive.Core.ReferenceFacts
import Vive.Core.Compaction
import Vive.Core.CursorBounds
import Vive.Core.RangeReference
import Vive.Core.ReferenceHistory

namespace Vive.Core.CursorBounds
open Reference

theorem Certificate.in_bounds {c : Certificate proc}
    (trace : Analysis.Visit (Step (c.config.graph proc)) start pc s)
    (hit : c.admits pc cursor = true) : s.read < s.cursorLength := by
  obtain ⟨fs,found,good⟩ := Analysis.FlowGraph.onVisit (meaning := Valid) c.closed (by simp [Valid])
    join_right (fun valid permitted => Event.apply_sound valid permitted) trace
  have use := (Bool.and_eq_true_iff.mp hit).2
  simp only [found, Option.any_some] at use
  exact inside_sound good use

variable {c : Config} {s t : Slots} {i d : Nat}

def sourceLength (s : Slots) (i : Nat) : Nat :=
  ((readLength s i).toOption).getD 0

def cursorState (s : Slots) (i : Nat) : Compaction Value :=
  match (liveAt s i).toOption with
  | some (.compact _ state) => state
  | _ => ⟨#[], 0, .empty⟩

def scalar (s : Slots) (i : Nat) : UInt64 :=
  ((readArg s (.reg i)).toOption).getD 0

def Config.project (c : Config) (s : Slots) : State :=
  let cursor := cursorState s c.cursor
  ⟨sourceLength s c.source, cursor.extent, cursor.kept.size + cursor.holes,
    scalar s c.index, scalar s c.limit, scalar s c.length⟩

private theorem scalar_seen (seen : readArg s (.reg i) = .ok w) : scalar s i = w := by
  simp [scalar, seen, Except.toOption]

private theorem source_seen (seen : readLength s i = .ok n) : sourceLength s i = n := by
  simp [sourceLength,seen,Except.toOption]

private theorem cursor_seen (seen : liveAt s i = .ok (.compact cap state)) : cursorState s i = state := by
  simp [cursorState, seen, Except.toOption]

private theorem project_eq (same : ∀ i ∈ c.slots, t[i]? = s[i]?) : c.project t = c.project s := by
  have src := same c.source (by simp [Config.slots])
  have cur := same c.cursor (by simp [Config.slots])
  have idx := same c.index (by simp [Config.slots])
  have lim := same c.limit (by simp [Config.slots])
  have len := same c.length (by simp [Config.slots])
  simp [Config.project, sourceLength, cursorState, scalar, readLength, readArg, liveAt, src, cur, idx, lim, len]

private theorem scalar_set (bound : d < s.size) (w : UInt64) :
    scalar (s.set! d (some (.word w))) i = if i = d then w else scalar s i := by
  by_cases same : i = d
  · subst i
    simp only [scalar, readArg, liveAt_set_self bound, bind, Except.bind, pure, Except.pure,
      Except.toOption, Option.getD_some, ↓reduceIte]
  · simp only [scalar, readArg, liveAt_set_other (Ne.symm same), same, ↓reduceIte]

private theorem source_set_other (away : d ≠ i) : sourceLength (s.set! d v) i = sourceLength s i := by
  simp only [sourceLength, readLength, liveAt_set_other away]

private theorem cursor_set_other (away : d ≠ i) : cursorState (s.set! d v) i = cursorState s i := by
  simp only [cursorState, liveAt_set_other away]

private theorem scalar_set_other (away : d ≠ i) : scalar (s.set! d v) i = scalar s i := by
  simp only [scalar, readArg, liveAt_set_other away]

private theorem distinct_pairs (unique : c.slots.Nodup) :
    c.source ≠ c.cursor ∧ c.source ≠ c.index ∧ c.source ≠ c.limit ∧ c.source ≠ c.length ∧
    c.cursor ≠ c.index ∧ c.cursor ≠ c.limit ∧ c.cursor ≠ c.length ∧
    c.index ≠ c.limit ∧ c.index ≠ c.length ∧ c.limit ≠ c.length := by
  simpa [Config.slots, List.nodup_cons, not_or, and_assoc] using unique

private theorem project_word (awaySource : d ≠ c.source) (awayCursor : d ≠ c.cursor)
    (bound : d < s.size) (w : UInt64) : c.project (s.set! d (some (.word w))) =
      {c.project s with
        word := if c.index = d then w else scalar s c.index,
        limit := if c.limit = d then w else scalar s c.limit,
        length := if c.length = d then w else scalar s c.length} := by
  simp only [Config.project, source_set_other awaySource, cursor_set_other awayCursor, scalar_set bound]

private theorem project_outside (outside : d ∉ c.slots) (v : Option Value) :
    c.project (s.set! d v) = c.project s := by
  apply project_eq
  intro i member
  apply Range.set_other
  simp only [List.mem_singleton]
  intro same
  exact outside (same ▸ member)

private theorem project_cursor (unique : c.slots.Nodup) (bound : c.cursor < s.size)
    (cap : Nat) (state : Compaction Value) :
    c.project (s.set! c.cursor (some (.compact cap state))) =
      {c.project s with cursorLength := state.extent, read := state.kept.size + state.holes} := by
  obtain ⟨sc, si, sl, sn, ci, cl, cn, il, inn, ln⟩ := distinct_pairs unique
  have live := cursor_seen (liveAt_set_self bound (.compact cap state))
  simp only [Config.project, source_set_other (Ne.symm sc), scalar_set_other ci,
    scalar_set_other cl, scalar_set_other cn, live]

private theorem project_source (unique : c.slots.Nodup) (v : Option Value) :
    c.project (s.set! c.source v) = {c.project s with sourceLength := sourceLength (s.set! c.source v) c.source} := by
  obtain ⟨sc, si, sl, sn, ci, cl, cn, il, inn, ln⟩ := distinct_pairs unique
  simp only [Config.project, cursor_set_other sc, scalar_set_other si,
    scalar_set_other sl, scalar_set_other sn]

private def bufferRead (s : Slots) (i : Nat) : Result (Nat × Array Value) := do
  match ← liveAt s i with
  | .buffer cap cells | .reference (.buffer cap cells) => pure (cap, cells)
  | _ => throw "reference: expected buffer"

private theorem buffer_length (read : bufferRead s i = .ok (cap, cells)) : sourceLength s i = cells.size := by
  cases found : liveAt s i with
  | error => simp [bufferRead, found, bind, Except.bind] at read
  | ok value =>
    cases value <;> simp [bufferRead, found, bind, Except.bind, pure, Except.pure] at read
    case buffer cap' cells' =>
      obtain ⟨rfl, rfl⟩ := read
      simp [sourceLength, readLength, found, bind, Except.bind, pure, Except.pure, Except.toOption]
    case reference target =>
      cases target <;> simp [bufferRead, found, bind, Except.bind, pure, Except.pure] at read
      obtain ⟨rfl, rfl⟩ := read
      simp [sourceLength, readLength, found, bind, Except.bind, pure, Except.pure, Except.toOption]

private def compactRead (s : Slots) (i : Nat) : Result (Nat × Compaction Value) := do
  let .compact cap state ← liveAt s i | throw "reference: expected compaction cursor"
  pure (cap, state)

private theorem compact_live (read : compactRead s i = .ok (cap, state)) :
    liveAt s i = .ok (.compact cap state) := by
  cases found : liveAt s i with
  | error => simp [compactRead, found, bind, Except.bind] at read
  | ok value =>
    cases value <;> simp [compactRead, found, bind, Except.bind, pure, Except.pure] at read
    obtain ⟨rfl, rfl⟩ := read
    rfl

private theorem next_read {before after : Compaction Value} {item : Value}
    (taken : before.next = some (item, after)) :
    after.kept.size + after.holes = before.kept.size + before.holes + 1 := by
  cases before using Compaction.casesUnread with
  | mk kept holes unread =>
    cases unread <;> simp [Compaction.next] at taken
    obtain ⟨rfl, rfl⟩ := taken
    dsimp only
    omega

private theorem keep_read {before after : Compaction Value} {item : Value}
    (kept : before.keep item = some after) :
    after.kept.size + after.holes = before.kept.size + before.holes := by
  unfold Compaction.keep at kept
  split at kept <;> try contradiction
  cases kept
  simp only [Array.size_push]
  omega

private theorem preserves (same : ∀ i, i ∉ changed → t[i]? = s[i]?) :
    (c.preserves (some changed)).permits (c.project s) (c.project t) := by
  unfold Config.preserves
  split
  · rename_i untouched
    apply project_eq
    intro i member
    apply same
    intro altered
    have no := List.all_eq_true.mp untouched i altered
    simp [List.contains_iff_mem, member] at no
  · trivial

private theorem ordinary (raw : runOp policy s m op = .ok out) :
    (c.preserves (Range.writtenSlots out.ok op)).permits (c.project s) (c.project out.slots) := by
  cases known : Range.writtenSlots out.ok op with
  | none => simp [Config.preserves, Event.permits]
  | some changed => exact preserves (Range.reference_writes raw known)

private theorem measure_permits (unique : c.slots.Nodup) (bound : c.length < s.size)
    (raw : runOp policy s m (.len c.length c.source) = .ok out) :
    Event.measure.permits (c.project s) (c.project out.slots) := by
  obtain ⟨sc, si, sl, sn, ci, cl, cn, il, inn, ln⟩ := distinct_pairs unique
  obtain ⟨n, seen, done⟩ := Result.bind_ok raw
  cases done
  change c.project (s.set! c.length (some (.word n.toUInt64))) = _
  rw [project_word (Ne.symm sn) (Ne.symm cn) bound]
  simp only [inn, ln, ↓reduceIte]
  have length := source_seen seen
  simp only [Config.project, length]

private theorem zero_permits (unique : c.slots.Nodup) (bound : c.index < s.size)
    (raw : runOp policy s m (.set c.index (.lit 0)) = .ok out) :
    Event.zero.permits (c.project s) (c.project out.slots) := by
  obtain ⟨sc, si, sl, sn, ci, cl, cn, il, inn, ln⟩ := distinct_pairs unique
  obtain ⟨w, loaded, done⟩ := Result.bind_ok raw
  have same : w = 0 := Except.ok.inj loaded.symm
  subst w
  cases done
  change c.project (s.set! c.index (some (.word 0))) = _
  rw [project_word (Ne.symm si) (Ne.symm ci) bound]
  simp only [Ne.symm il, Ne.symm inn, ↓reduceIte]
  rfl

private theorem increment_permits (unique : c.slots.Nodup) (bound : c.index < s.size)
    (raw : runOp policy s m (.bin .add c.index (.reg c.index) (.lit 1)) = .ok out) :
    Event.increment.permits (c.project s) (c.project out.slots) := by
  obtain ⟨sc, si, sl, sn, ci, cl, cn, il, inn, ln⟩ := distinct_pairs unique
  obtain ⟨x, seen, tail⟩ := Result.bind_ok raw
  obtain ⟨one, loaded, done⟩ := Result.bind_ok tail
  have same : one = 1 := Except.ok.inj loaded.symm
  subst one
  cases done
  change c.project (s.set! c.index (some (.word (x+1)))) = _
  rw [project_word (Ne.symm si) (Ne.symm ci) bound]
  simp only [Ne.symm il, Ne.symm inn, ↓reduceIte]
  simp only [Config.project, scalar_seen seen]

private theorem increment_swap (unique : c.slots.Nodup) (bound : c.index < s.size)
    (raw : runOp policy s m (.bin .add c.index (.lit 1) (.reg c.index)) = .ok out) :
    Event.increment.permits (c.project s) (c.project out.slots) := by
  apply increment_permits (policy := policy) (m := m) unique bound
  cases seen : readArg s (.reg c.index) <;>
    simpa [runOp, readArg, seen, bind, Except.bind, pure, Except.pure, IR.Bin.eval, UInt64.add_comm] using raw

private theorem ordered_permits (ordered : (scalar s i).toNat < (scalar s j).toNat) :
    (if i == c.index && j == c.limit then Event.test else
      if i == c.limit && j == c.length then Event.limitTest else Event.keep).permits (c.project s) (c.project s) := by
  split
  · rename_i matched
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    exact ⟨rfl, ordered⟩
  · split
    · rename_i matched
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      obtain ⟨rfl, rfl⟩ := matched
      exact ⟨rfl, ordered⟩
    · rfl

private theorem compare_permits (raw : runOp policy s m (.cmp fn a b) = .ok out) :
    (c.compare fn a b out.ok).permits (c.project s) (c.project out.slots) := by
  obtain ⟨l, left, tail⟩ := Result.bind_ok raw
  obtain ⟨r, right, done⟩ := Result.bind_ok tail
  cases done
  cases yes : fn.eval l r <;> cases fn <;> cases a <;> cases b <;>
    try { simpa only [Config.compare, yes] using (show Event.keep.permits (c.project s) (c.project s) from rfl) }
  · apply ordered_permits
    simp only [IR.Cmp.eval, decide_eq_false_iff_not, UInt64.le_iff_toNat_le] at yes
    rw [scalar_seen right, scalar_seen left]
    omega
  · apply ordered_permits
    simp only [IR.Cmp.eval, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at yes
    simpa only [scalar_seen left, scalar_seen right] using yes

private theorem opened_permits (unique : c.slots.Nodup) (bound : c.cursor < s.size)
    (raw : runOp policy s m (.compactOpen c.cursor c.source (.lit 0)) = .ok out) :
    Event.opened.permits (c.project s) (c.project out.slots) := by
  obtain ⟨⟨cap, cells⟩, read, done⟩ := Result.bind_ok raw
  change bufferRead s c.source = .ok (cap, cells) at read
  simp [readArg] at done
  cases done
  change Event.opened.permits (c.project s)
    (c.project ((s.set! c.source none).set! c.cursor (some (.compact cap (.start cells)))))
  have bound' : c.cursor < (s.set! c.source none).size := by simpa [Array.set!_eq_setIfInBounds] using bound
  unfold Event.permits
  rw [project_cursor unique bound', project_source unique]
  simp [Compaction.start, Compaction.extent, Config.project, buffer_length read]

private theorem next_permits (unique : c.slots.Nodup) (bound : c.cursor < s.size)
    (outside : dst ∉ c.slots)
    (raw : runOp policy s m (.compactNext c.cursor dst) = .ok out) :
    (if out.ok then Event.next else Event.keep).permits (c.project s) (c.project out.slots) := by
  obtain ⟨⟨cap, state⟩, read, done⟩ := Result.bind_ok raw
  change compactRead s c.cursor = .ok (cap, state) at read
  cases taken : state.next with
  | none =>
    simp only [taken, pure, Except.pure] at done
    cases done
    rfl
  | some pair =>
    obtain ⟨item, after⟩ := pair
    simp only [taken, pure, Except.pure] at done
    cases done
    change c.project ((s.set! c.cursor (some (.compact cap after))).set! dst (some item)) = _
    rw [project_outside outside, project_cursor unique bound]
    have before := cursor_seen (compact_live read)
    simp only [Config.project, before, Compaction.next_extent state after item taken, next_read taken]

private theorem keep_permits (unique : c.slots.Nodup) (bound : c.cursor < s.size)
    (outside : src ∉ c.slots)
    (raw : runOp policy s m (.compactKeep c.cursor src) = .ok out) :
    Event.keep.permits (c.project s) (c.project out.slots) := by
  obtain ⟨⟨cap, state⟩, read, tail⟩ := Result.bind_ok raw
  change compactRead s c.cursor = .ok (cap, state) at read
  obtain ⟨item, _, done⟩ := Result.bind_ok tail
  cases kept : state.keep item with
  | none =>
    simp only [kept, pure, Except.pure] at done
    cases done
    rfl
  | some after =>
    simp only [kept, pure, Except.pure] at done
    cases done
    change c.project ((s.set! c.cursor (some (.compact cap after))).set! src none) = _
    rw [project_outside outside, project_cursor unique bound]
    have before := cursor_seen (compact_live read)
    simp only [Config.project, before, Compaction.keep_extent state after item kept, keep_read kept]

private theorem last_preserves (raw : runOp policy s m (.compactLast dst cursor) = .ok out) :
    (c.preserves (some (if out.ok then [dst] else []))).permits (c.project s) (c.project out.slots) := by
  obtain ⟨⟨cap, state⟩, _, done⟩ := Result.bind_ok raw
  cases last : state.kept.back? with
  | none =>
    simp only [last, pure, Except.pure] at done
    cases done
    exact preserves (fun _ _ => rfl)
  | some item =>
    simp only [last, pure, Except.pure] at done
    cases done
    exact preserves (Range.set_other dst _)

private theorem run_permits (unique : c.slots.Nodup)
    (frame : ∀ i ∈ c.slots, i < s.size)
    (raw : runOp policy s m op = .ok out) :
    (c.event out.ok op).permits (c.project s) (c.project out.slots) := by
  cases op <;> try exact ordinary raw
  case len d src =>
    simp only [Config.event]
    split
    · rename_i hit
      simp only [Bool.and_eq_true, beq_iff_eq] at hit
      obtain ⟨rfl, rfl⟩ := hit
      exact measure_permits unique (frame _ (by simp [Config.slots])) raw
    · exact ordinary raw
  case compactOpen dst src start =>
    simp only [Config.event]
    split
    · rename_i hit
      simp only [Bool.and_eq_true, beq_iff_eq] at hit
      obtain ⟨⟨rfl, rfl⟩, zero⟩ := hit
      subst start
      exact opened_permits unique (frame _ (by simp [Config.slots])) raw
    · trivial
  case set d a =>
    cases a with
    | reg => exact ordinary raw
    | lit n =>
      simp only [Config.event]
      split
      · rename_i hit
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        exact zero_permits unique (frame _ (by simp [Config.slots])) raw
      · exact ordinary raw
  case bin fn d a b =>
    cases fn <;> cases a <;> cases b <;> try exact ordinary raw
    all_goals
      simp only [Config.event]
      split
      · rename_i hit
        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hit
        obtain ⟨rfl, rfl, rfl⟩ := hit
        first
        | exact increment_permits unique (frame _ (by simp [Config.slots])) raw
        | exact increment_swap unique (frame _ (by simp [Config.slots])) raw
      · exact ordinary raw
  case cmp fn a b => exact compare_permits raw
  case compactNext cursor dst =>
    simp only [Config.event]
    split
    · rename_i hit
      have matched : cursor = c.cursor ∧ dst ∉ c.slots := by simpa [List.contains_iff_mem] using hit
      obtain ⟨rfl, outside⟩ := matched
      exact next_permits unique (frame _ (by simp [Config.slots])) outside raw
    · trivial
  case compactKeep cursor src =>
    simp only [Config.event]
    split
    · rename_i hit
      have matched : cursor = c.cursor ∧ src ∉ c.slots := by simpa [List.contains_iff_mem] using hit
      obtain ⟨rfl, outside⟩ := matched
      exact keep_permits unique (frame _ (by simp [Config.slots])) outside raw
    · trivial
  case compactLast dst cursor => exact last_preserves raw

private theorem raw_size (edge : Reference.RawStep proc policy pc s dst t) : t.size = s.size := by
  cases edge with
  | scheduled _ event => exact event.size
  | jump _ | denied _ _ | windowRefused _ => rfl
  | op _ raw => exact run_size raw
  | call _ _ _ => simp only [restoreArgs_size, moveArgs_size]

private theorem visit_size (trace : Analysis.Visit (Reference.RawStep proc policy) start pc s) : s.size = start.size := by
  induction trace with
  | entry => rfl
  | next _ edge prior => exact (raw_size edge).trans prior

private theorem step_edge {s t : State} (atPC : proc.code[pc]? = some (.step op yes no))
    (permitted : (c.event ok op).permits s t) :
    Step (c.graph proc) pc s (if ok then yes else no) t := by
  refine ⟨_, ?_, permitted⟩
  cases ok <;> simp [Config.graph, atPC, Config.edges]

private theorem project_visit (unique : c.slots.Nodup)
    (frame : ∀ i ∈ c.slots, i < start.size)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start pc s) :
    Analysis.Visit (Step (c.graph proc)) (c.project start) pc (c.project s) := by
  induction trace with
  | entry => exact .entry
  | @next pc before dst after prior edge visited =>
    apply Analysis.Visit.next visited
    cases edge with
    | jump atPC =>
      refine ⟨Event.keep, ?_, rfl⟩
      simp [Config.graph, atPC, Config.edges]
    | op atPC raw =>
      apply step_edge atPC
      apply run_permits unique _ raw
      intro i member
      rw [visit_size prior]
      exact frame i member
    | scheduled atPC event =>
      apply step_edge atPC
      cases event <;> exact True.intro
    | denied atPC why =>
      apply step_edge (ok := false) atPC
      cases why <;> first | exact preserves (fun _ _ => rfl) | exact True.intro
    | windowRefused atPC =>
      apply step_edge (ok := false) atPC
      exact preserves (fun _ _ => rfl)
    | call atPC ok returned =>
      apply step_edge atPC
      exact preserves (Range.call_other _ returned _)

/-- Admission is justified on actual interpreter histories. Arbitrary root
    values remain permitted; only the physical frame size is required. -/
theorem Certificate.reference_bound {cert : Certificate proc}
    (path : History p policy proc start pc s)
    (shape : proc.decl.slots.length ≤ start.size) (hit : cert.admits pc cursor = true) :
    (cursorState s cursor).kept.size + (cursorState s cursor).holes < (cursorState s cursor).extent := by
  have frame : ∀ i ∈ cert.config.slots, i < start.size := by
    intro i member
    have inside : i < proc.decl.slots.length := by simpa using List.all_eq_true.mp cert.inFrame i member
    exact Nat.lt_of_lt_of_le inside shape
  have safe := cert.in_bounds (project_visit cert.distinct frame path.toRaw) hit
  have same : cursor = cert.config.cursor := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
  simpa only [Config.project, same] using safe

/-- The machine's entry construction and checked incoming arities establish
    the frame shape on every reachable prefix, including unfinished calls. -/
theorem Certificate.reachable_bound {cert : Certificate proc}
    (reach : Reachable p policy root args initial proc pc s)
    (rootMember : root ∈ p.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity p proc = true) (hit : cert.admits pc cursor = true) :
    (cursorState s cursor).kept.size + (cursorState s cursor).holes < (cursorState s cursor).extent := by
  obtain ⟨start, path⟩ := reach.history
  apply cert.reference_bound path _ hit
  rw [← path.frame_size, reach.frame_size rootMember rootShape arity]
  exact Nat.le_refl _

theorem Plan.reachable_bound {plan : Plan proc}
    (reach : Reachable p policy root args initial proc pc s)
    (rootMember : root ∈ p.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity p proc = true) (hit : plan.admits pc cursor = true) :
    (cursorState s cursor).kept.size + (cursorState s cursor).holes < (cursorState s cursor).extent := by
  obtain ⟨cert, _, admitted⟩ := List.any_eq_true.mp hit
  exact cert.reachable_bound reach rootMember rootShape arity admitted

private theorem next_when_inside (view : liveAt s cursor = .ok (.compact cap state))
    (inside : state.kept.size + state.holes < state.extent) :
    ∃ item updated, state.next = some (item, updated) ∧
      runOp policy s m (.compactNext cursor dst) =
        .ok ⟨true, (s.set! cursor (some (.compact cap updated))).set! dst (some item), m⟩ := by
  cases state using Compaction.casesUnread with
  | mk kept holes unread =>
    cases unread with
    | nil => simp [Compaction.extent] at inside
    | cons item rest =>
      refine ⟨item, ⟨kept, holes+1, rest⟩, rfl, ?_⟩
      have reader : compactRead s cursor = .ok (cap, ⟨kept, holes, item :: rest⟩) := by
        simp [compactRead, view, bind, Except.bind, pure, Except.pure]
      change (compactRead s cursor >>= _) = _
      rw [reader]
      rfl

/-- An admitted next on a real history has an unread element. It executes the
    unchanged ownership transfer; only its ordinary empty-cursor edge is dead. -/
theorem Plan.reference_next {plan : Plan proc}
    (path : History p policy proc start pc s) (shape : proc.decl.slots.length ≤ start.size)
    (hit : plan.admits pc cursor = true) (view : liveAt s cursor = .ok (.compact cap state)) :
    ∃ item updated, state.next = some (item, updated) ∧
      runOp policy s m (.compactNext cursor dst) =
        .ok ⟨true, (s.set! cursor (some (.compact cap updated))).set! dst (some item), m⟩ := by
  obtain ⟨cert, _, admitted⟩ := List.any_eq_true.mp hit
  have bound := cert.reference_bound path shape admitted
  rw [cursor_seen view] at bound
  exact next_when_inside view bound

theorem Plan.reachable_next {plan : Plan proc}
    (reach : Reachable p policy root args initial proc pc s)
    (rootMember : root ∈ p.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity p proc = true) (hit : plan.admits pc cursor = true)
    (view : liveAt s cursor = .ok (.compact cap state)) :
    ∃ item updated, state.next = some (item, updated) ∧
      runOp policy s m (.compactNext cursor dst) =
        .ok ⟨true, (s.set! cursor (some (.compact cap updated))).set! dst (some item), m⟩ := by
  have bound := plan.reachable_bound reach rootMember rootShape arity hit
  rw [cursor_seen view] at bound
  exact next_when_inside view bound

end Vive.Core.CursorBounds
