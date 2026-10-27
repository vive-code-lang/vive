import Std

/-!
Local programs are finite lists of resource operations. A task is checked once against its
initial inventory. The scheduler can interleave any two instructions with cancellation,
mailbox retirement, or cleanup completion. The raw machine executes without the checker.
-/

namespace Vive.Concurrent

inductive Place where
  | task (id : Nat)
  | mailbox (id : Nat)
  | cleanup
  | finished
  deriving DecidableEq, Repr

inductive Op (R : Type) where
  | send (mailbox : Nat) (resource : R)
  | receive (mailbox : Nat) (resource : R)
  | release (resource : R)
  deriving Repr

variable {R : Type} [DecidableEq R]

/-- The initial context is a finite list of owned resource names. Normal exit requires
    an empty context. A receive names the resource to match in a mailbox. -/
def accepts : List R → List (Op R) → Bool
  | own, [] => own.isEmpty
  | own, .send _ r :: rest | own, .release r :: rest =>
      decide (r ∈ own) && accepts (own.erase r) rest
  | own, .receive _ r :: rest =>
      decide (r ∉ own) && accepts (r :: own) rest

abbrev Bags (R : Type) := Place → List R

structure World (R : Type) where
  bags : Bags R
  program : Nat → Option (List (Op R))
  mailboxOpen : Nat → Bool

private def put {K V : Type} [DecidableEq K] (f : K → V) (key : K) (value : V) : K → V :=
  fun k => if k = key then value else f k

private def move (bags : Bags R) (src dst : Place) (r : R) : Bags R :=
  put (put bags src ((bags src).erase r)) dst (r :: bags dst)

private def gather (bags : Bags R) (src : Place) : Bags R :=
  put (put bags src []) .cleanup (bags src ++ bags .cleanup)

private def advance (w : World R) (a : Nat) (rest : List (Op R)) (src dst : Place) (r : R) :
    World R :=
  { w with bags := move w.bags src dst r, program := put w.program a (some rest) }

private def cancel (w : World R) (a : Nat) : World R :=
  { w with bags := gather w.bags (.task a), program := put w.program a none }

private def close (w : World R) (q : Nat) : World R :=
  { w with bags := gather w.bags (.mailbox q), mailboxOpen := put w.mailboxOpen q false }

inductive Event (R : Type) where
  | run (task : Nat)
  | cancelTask (task : Nat)
  | closeMailbox (mailbox : Nat)
  | completeCleanup (resource : R)
  deriving Repr

inductive Fault where
  | staleHandle
  | leakedAtExit
  deriving DecidableEq, Repr

/-- Selecting a task whose receive cannot proceed leaves the world unchanged. A close
    wakes a sender or receiver with failure on its next instruction, unwinding the task.
    Cleanup completion is an external successful event. It need never arrive. -/
def tick (w : World R) : Event R → Except Fault (World R)
  | .cancelTask a => .ok (cancel w a)
  | .closeMailbox q => .ok (close w q)
  | .completeCleanup r =>
      if r ∈ w.bags .cleanup then .ok { w with bags := move w.bags .cleanup .finished r }
      else .ok w
  | .run a =>
      match w.program a with
      | none => .ok w
      | some [] =>
          if (w.bags (.task a)).isEmpty then .ok { w with program := put w.program a none }
          else .error .leakedAtExit
      | some (.send q r :: rest) =>
          if r ∈ w.bags (.task a) then
            if w.mailboxOpen q then .ok (advance w a rest (.task a) (.mailbox q) r)
            else .ok (cancel w a)
          else .error .staleHandle
      | some (.receive q r :: rest) =>
          if w.mailboxOpen q then
            if r ∈ w.bags (.mailbox q) then .ok (advance w a rest (.mailbox q) (.task a) r)
            else .ok w
          else .ok (cancel w a)
      | some (.release r :: rest) =>
          if r ∈ w.bags (.task a) then .ok (advance w a rest (.task a) .cleanup r)
          else .error .staleHandle

def run (w : World R) : List (Event R) → Except Fault (World R)
  | [] => .ok w
  | e :: es => (tick w e).bind (fun next => run next es)

/-- The proof tracks one holder per issued resource. The raw inventory can represent
    zero, one, or several occurrences, including duplicates in the same place. -/
def Represents (bags : Bags R) (owner : R → Option Place) : Prop :=
  ∀ r p, (bags p).count r = if owner r = some p then 1 else 0

def Accounted (issued : R → Bool) (bags : Bags R) : Prop :=
  ∃ owner : R → Option Place, Represents bags owner ∧ ∀ r, (owner r).isSome = issued r

structure Valid (issued : R → Bool) (w : World R) : Prop where
  accounted : Accounted issued w.bags
  checked : ∀ a, accepts (w.bags (.task a)) ((w.program a).getD []) = true
  closedEmpty : ∀ q, w.mailboxOpen q = false → w.bags (.mailbox q) = []

private theorem represented_holder {bags : Bags R} {owner : R → Option Place}
    (rep : Represents bags owner) {p : Place} {r : R} (mem : r ∈ bags p) :
    owner r = some p := by
  have h := rep r p
  have ht : 0 < (bags p).count r := List.count_pos_iff.mpr mem
  split at h <;> simp_all

private theorem accounted_move {issued : R → Bool} {bags : Bags R} {src dst : Place} {r : R}
    (acc : Accounted issued bags) (diff : src ≠ dst) (mem : r ∈ bags src) :
    Accounted issued (move bags src dst r) := by
  obtain ⟨owner, rep, supply⟩ := acc
  have held := represented_holder rep mem
  unfold Represents at rep
  refine ⟨put owner r (some dst), ?_, ?_⟩
  · intro k p
    by_cases eqk : k = r <;> by_cases eqs : p = src <;> by_cases eqd : p = dst <;>
      simp_all [move, put, List.count_erase, List.count_cons, rep] <;>
      simp_all [eq_comm]
  · intro k
    rw [← supply]
    by_cases h : k = r <;> simp_all [put]

private theorem accounted_gather {issued : R → Bool} {bags : Bags R} {src : Place}
    (acc : Accounted issued bags) (distinct : src ≠ .cleanup) :
    Accounted issued (gather bags src) := by
  obtain ⟨owner, rep, supply⟩ := acc
  unfold Represents at rep
  let next := fun r => if owner r = some src then some Place.cleanup else owner r
  refine ⟨next, ?_, ?_⟩
  · intro k p
    by_cases held : owner k = some src <;> by_cases eqs : p = src <;>
      by_cases eqc : p = .cleanup <;> simp_all [gather, put, next, List.count_append, rep] <;>
      simp_all [eq_comm]
  · intro k
    rw [← supply]
    by_cases h : owner k = some src <;> simp_all [next]

private theorem valid_cancel {issued : R → Bool} {w : World R} (hw : Valid issued w) (a : Nat) :
    Valid issued (cancel w a) := by
  refine ⟨accounted_gather hw.accounted (by simp), ?_, ?_⟩
  · intro b
    by_cases h : b = a
    · simp [cancel, gather, put, h, accepts]
    · simpa [cancel, gather, put, h] using hw.checked b
  · intro q h
    simpa [cancel, gather, put] using hw.closedEmpty q h

private theorem valid_close {issued : R → Bool} {w : World R} (hw : Valid issued w) (q : Nat) :
    Valid issued (close w q) := by
  refine ⟨accounted_gather hw.accounted (by simp), ?_, ?_⟩
  · intro a
    simpa [close, gather, put] using hw.checked a
  · intro p h
    by_cases eq : p = q
    · simp [close, gather, put, eq]
    · simpa [close, gather, put, eq] using hw.closedEmpty p (by simpa [close, put, eq] using h)

private theorem valid_advance {issued : R → Bool} {w : World R} {a : Nat} {rest : List (Op R)}
    {src dst : Place} {r : R} (hw : Valid issued w) (diff : src ≠ dst)
    (mem : r ∈ w.bags src) (self : accepts (move w.bags src dst r (.task a)) rest = true)
    (other : ∀ b, b ≠ a → Place.task b ≠ src ∧ Place.task b ≠ dst)
    (destOpen : ∀ q, Place.mailbox q = dst → w.mailboxOpen q = true) :
    Valid issued (advance w a rest src dst r) := by
  refine ⟨accounted_move hw.accounted diff mem, ?_, ?_⟩
  · intro b
    by_cases eq : b = a
    · simpa [advance, put, eq] using self
    · obtain ⟨hs, hd⟩ := other b eq
      simpa [advance, move, put, eq, hs, hd] using hw.checked b
  · intro q h
    have empty := hw.closedEmpty q h
    have hd : Place.mailbox q ≠ dst := by
      intro e
      have h' := destOpen q e
      simp_all [advance]
    by_cases hs : Place.mailbox q = src
    · subst src
      simp [empty] at mem
    · simp [advance, move, put, hd, hs, empty]

private def Safe (issued : R → Bool) : Except Fault (World R) → Prop
  | .ok w => Valid issued w
  | .error _ => False

private theorem tick_safe {issued : R → Bool} {w : World R} (hw : Valid issued w) (e : Event R) :
    Safe issued (tick w e) := by
  cases e with
  | cancelTask a => exact valid_cancel hw a
  | closeMailbox q => exact valid_close hw q
  | completeCleanup r =>
    by_cases hm : r ∈ w.bags .cleanup
    · simp only [tick, if_pos hm, Safe]
      refine ⟨accounted_move hw.accounted (by simp) hm, ?_, ?_⟩
      · intro a
        simpa [move, put] using hw.checked a
      · intro q
        simpa [move, put] using hw.closedEmpty q
    · simpa [tick, hm, Safe] using hw
  | run a =>
    have typed := hw.checked a
    cases pc : w.program a with
    | none => simpa [tick, pc, Safe] using hw
    | some body =>
      cases body with
      | nil =>
        have empty : w.bags (.task a) = [] := by simpa [pc, accepts] using typed
        simp only [tick, pc, empty, List.isEmpty_nil, ↓reduceIte, Safe]
        refine ⟨hw.accounted, ?_, hw.closedEmpty⟩
        intro b
        by_cases eq : b = a
        · simp [put, eq, empty, accepts]
        · simpa [put, eq] using hw.checked b
      | cons op rest =>
        cases op with
        | send q r =>
          simp [pc, accepts] at typed
          obtain ⟨mem, restOK⟩ := typed
          cases openQ : w.mailboxOpen q
          · simpa [tick, pc, mem, openQ, Safe] using valid_cancel hw a
          · simp [tick, pc, mem, openQ, Safe]
            apply valid_advance hw (by simp) mem
            · simpa [move, put] using restOK
            · simp
            · simpa using openQ
        | receive q r =>
          simp [pc, accepts] at typed
          cases openQ : w.mailboxOpen q
          · simpa [tick, pc, openQ, Safe] using valid_cancel hw a
          · by_cases mem : r ∈ w.bags (.mailbox q)
            · simp [tick, pc, openQ, mem, Safe]
              apply valid_advance hw (by simp) mem
              · simpa [move, put] using typed.2
              · simp
              · simp
            · simpa [tick, pc, openQ, mem, Safe] using hw
        | release r =>
          simp [pc, accepts] at typed
          obtain ⟨mem, restOK⟩ := typed
          simp [tick, pc, mem, Safe]
          apply valid_advance hw (by simp) mem
          · simpa [move, put] using restOK
          · simp
          · simp

/-- Universal over finite scheduler choices, including cancellation before or after
    any handoff. Local programs are checked only in the initial hypothesis. -/
theorem all_schedules {issued : R → Bool} {w : World R} (hw : Valid issued w)
    (schedule : List (Event R)) :
    ∃ final, run w schedule = .ok final ∧ Valid issued final := by
  induction schedule generalizing w with
  | nil => exact ⟨w, rfl, hw⟩
  | cons e es ih =>
    have safe := tick_safe hw e
    cases result : tick w e with
    | error fault => simp [result, Safe] at safe
    | ok next =>
      obtain ⟨final, out, hf⟩ := ih (by simpa [result, Safe] using safe : Valid issued next)
      exact ⟨final, by simpa [run, result] using out, hf⟩

/-- A worker and a queue cannot both have the same resource. This also covers
    two different workers, cleanup, and the terminal receipt collection. -/
theorem exclusive {issued : R → Bool} {w : World R} (hw : Valid issued w) {r : R} {p q : Place}
    (hp : r ∈ w.bags p) (hq : r ∈ w.bags q) : p = q := by
  obtain ⟨_, rep, _⟩ := hw.accounted
  have pOwn := represented_holder rep hp
  have qOwn := represented_holder rep hq
  simp_all

/-- Includes duplicates at a single location, such as two receipts for one ID. -/
theorem count_le_one {issued : R → Bool} {w : World R} (hw : Valid issued w) (r : R) (p : Place) :
    (w.bags p).count r ≤ 1 := by
  obtain ⟨_, rep, _⟩ := hw.accounted
  rw [rep r p]
  split <;> decide

/-- Every issued resource has a concrete occurrence, even after all of its former
    owners have been cancelled. -/
theorem never_lost {issued : R → Bool} {w : World R} (hw : Valid issued w) {r : R}
    (live : issued r = true) : ∃ p, (w.bags p).count r = 1 := by
  obtain ⟨owner, rep, supply⟩ := hw.accounted
  cases held : owner r with
  | none =>
    have := supply r
    simp_all
  | some p => exact ⟨p, by simp [rep r p, held]⟩

theorem no_handles_after_exit {issued : R → Bool} {w : World R} (hw : Valid issued w) {a : Nat}
    (halt : w.program a = none) : w.bags (.task a) = [] := by
  simpa [accepts, halt] using hw.checked a

theorem completed_is_not_pending {issued : R → Bool} {w : World R} (hw : Valid issued w) {r : R}
    (receipt : r ∈ w.bags .finished) : tick w (.completeCleanup r) = .ok w := by
  have done : r ∉ w.bags .cleanup := by
    intro pending
    have := exclusive hw receipt pending
    contradiction
  simp [tick, done]

private theorem tick_keeps_exit {w w' : World R} {a : Nat} {e : Event R}
    (dead : w.program a = none) (ran : tick w e = .ok w') : w'.program a = none := by
  cases e with
  | run b =>
    by_cases same : a = b
    · subst b
      simp [tick, dead] at ran
      simpa [← ran] using dead
    · simp only [tick] at ran
      repeat' split at ran
      all_goals simp_all [advance, cancel, put] <;> subst w' <;> simp [put, same, dead]
  | cancelTask b =>
    simp [tick] at ran
    subst w'
    by_cases same : a = b <;> simp [cancel, put, same, dead]
  | closeMailbox q =>
    simp [tick] at ran
    simpa [← ran, close] using dead
  | completeCleanup r =>
    simp only [tick] at ran
    split at ran <;> simp_all <;> subst w' <;> exact dead

/-- Scheduling never restarts an exited or unlaunched task. This does not require
    type checking, and enables a supervisor to track a finite set of child IDs. -/
theorem program_stays_absent {w w' : World R} {a : Nat} {sched : List (Event R)}
    (dead : w.program a = none) (ran : run w sched = .ok w') : w'.program a = none := by
  induction sched generalizing w with
  | nil =>
    simp [run] at ran
    simpa [← ran] using dead
  | cons e es ih =>
    cases result : tick w e with
    | error f => simp [run, result, Except.bind] at ran
    | ok next =>
      apply ih (w := next) (tick_keeps_exit dead result)
      simpa [run, result, Except.bind] using ran

theorem finished_stays_finished {w w' : World R} {r : R} {e : Event R}
    (past : r ∈ w.bags .finished) (ran : tick w e = .ok w') : r ∈ w'.bags .finished := by
  cases e <;> simp only [tick] at ran <;> (repeat' split at ran) <;>
    cases ran <;> simp_all [advance, close, cancel, move, gather, put]

theorem finished_iff {w w' : World R} {r : R} {e : Event R}
    (ran : tick w e = .ok w') :
    r ∈ w'.bags .finished ↔ r ∈ w.bags .finished ∨ (e = .completeCleanup r ∧ r ∈ w.bags .cleanup) := by
  cases e <;> simp only [tick] at ran <;> (repeat' split at ran) <;>
    cases ran <;> simp [advance, close, cancel, move, gather, put]
  all_goals
    rename_i k h
    by_cases same : r = k <;> simp_all [eq_comm, or_comm]

theorem terminal_stays_terminal {w w' : World R} {r : R} {e : Event R}
    (past : r ∈ w.bags .cleanup ∨ r ∈ w.bags .finished) (ran : tick w e = .ok w') :
    r ∈ w'.bags .cleanup ∨ r ∈ w'.bags .finished := by
  obtain pending | finished := past
  · cases e <;> simp only [tick] at ran <;> (repeat' split at ran) <;>
      cases ran <;> simp_all [advance, close, cancel, move, gather, put]
    rename_i k _
    by_cases same : r = k
    · simp [same]
    · exact Or.inl ((List.mem_erase_of_ne same).mpr pending)
  · exact Or.inr (finished_stays_finished finished ran)

/-- Program steps and cleanup completions, without forced shutdown. -/
def Ordinary : Event R → Prop
  | .run _ | .completeCleanup _ => True
  | _ => False

theorem ordinary_cleanup {w w' : World R} {e : Event R}
    (opened : ∀ q, w.mailboxOpen q = true) (ordinary : Ordinary e) (ran : tick w e = .ok w') :
    (∀ q, w'.mailboxOpen q = true) ∧ ∀ r, r ∈ w'.bags .cleanup →
    r ∈ w.bags .cleanup ∨ ∃ a rest, e = .run a ∧ w.program a = some (.release r :: rest) ∧
      r ∈ w.bags (.task a) := by
  cases e with
  | cancelTask | closeMailbox => contradiction
  | run a =>
    simp only [tick, opened, ↓reduceIte] at ran
    (repeat' split at ran) <;> cases ran <;> simp [advance, move, put, opened]
    all_goals
      first
      | exact fun _ h => Or.inl h
      | exact ⟨Or.inr ⟨⟨_, by assumption⟩, by assumption⟩, fun _ h => Or.inl h⟩
  | completeCleanup k =>
    simp only [tick] at ran
    split at ran <;> cases ran <;> simp [move, put, opened]
    exact fun _ => List.mem_of_mem_erase

/-- A supervisor can certify completion once all tasks have exited, all mailboxes
    have closed, and cleanup is empty. The safety theorem does not assert that any
    particular scheduler or external finalizer will bring the world to this state. -/
theorem quiescent_receipts {issued : R → Bool} {w : World R} (hw : Valid issued w)
    (exited : ∀ a, w.program a = none) (closed : ∀ q, w.mailboxOpen q = false)
    (drained : w.bags .cleanup = []) {r : R} (hr : issued r = true) :
    (w.bags .finished).count r = 1 := by
  obtain ⟨p, atP⟩ := never_lost hw hr
  cases p with
  | task a => simp [no_handles_after_exit hw (exited a)] at atP
  | mailbox q => simp [hw.closedEmpty q (closed q)] at atP
  | cleanup => simp [drained] at atP
  | finished => exact atP


/-- Rename only resource identities. Task and mailbox positions keep their meaning. -/
def Op.relabel (f : α → β) : Op α → Op β
  | .send q x => .send q (f x)
  | .receive q x => .receive q (f x)
  | .release x => .release (f x)

def World.relabel (f : α → β) (w : World α) : World β where
  bags p := (w.bags p).map f
  program a := (w.program a).map (List.map (Op.relabel f))
  mailboxOpen := w.mailboxOpen

theorem relabel_mem (f : α → β) (inj : ∀ {x y}, f x = f y → x = y) (x : α) (xs : List α) :
    f x ∈ xs.map f ↔ x ∈ xs :=
  ⟨fun h => by obtain ⟨y, hy, he⟩ := List.mem_map.mp h; exact inj he ▸ hy,
   fun h => List.mem_map.mpr ⟨x,h,rfl⟩⟩

theorem relabel_erase [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ {x y : α}, f x = f y → x = y) (xs : List α) (v : α) :
    (xs.map f).erase (f v) = (xs.erase v).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = v
    · subst x; simp
    · have neq : f x ≠ f v := fun h => eq (inj h)
      simp [List.erase_cons, eq, neq, ih]

private theorem same_world {x y : World α} (bags : x.bags = y.bags) (pc : x.program = y.program)
    (openQ : x.mailboxOpen = y.mailboxOpen) : x = y := by cases x; cases y; simp_all

private theorem relabel_pc (f : α → β) (w : World α) (a : Nat) (v : Option (List (Op α))) :
    ({w with program := put w.program a v}).relabel f =
      {w.relabel f with program := put (w.relabel f).program a (v.map (List.map (Op.relabel f)))} := by
  apply same_world
  · rfl
  · funext b
    by_cases h : b = a <;> simp [World.relabel, put, h]
  · rfl

private theorem relabel_advance [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ {x y}, f x = f y → x = y) (w : World α) (a : Nat) (rest : List (Op α)) (src dst : Place) (r : α) :
    (advance w a rest src dst r).relabel f = advance (w.relabel f) a (rest.map (Op.relabel f)) src dst (f r) := by
  apply same_world
  · funext p
    by_cases d : p = dst <;> by_cases s : p = src <;> by_cases coincident : src = dst <;>
      simp [World.relabel, advance, move, put, d, s, coincident, relabel_erase f inj]
  · funext b
    by_cases h : b = a <;> simp [World.relabel, advance, put, h]
  · rfl

private theorem relabel_cancel (f : α → β) (w : World α) (a : Nat) :
    (cancel w a).relabel f = cancel (w.relabel f) a := by
  apply same_world
  · funext p
    by_cases cleanup : p = .cleanup <;> by_cases src : p = .task a <;>
      simp [World.relabel, cancel, gather, put, cleanup, src]
  · funext b
    by_cases h : b = a <;> simp [World.relabel, cancel, put, h]
  · rfl

private theorem mapped_program (f : α → β) (w : World α) (a : Nat) :
    (w.relabel f).program a = (w.program a).map (List.map (Op.relabel f)) := rfl
private theorem mapped_bags (f : α → β) (w : World α) (p : Place) :
    (w.relabel f).bags p = (w.bags p).map f := rfl
private theorem mapped_open (f : α → β) (w : World α) (q : Nat) :
    (w.relabel f).mailboxOpen q = w.mailboxOpen q := rfl

/-- The real local scheduler step, including faults and stuttering, commutes with
    every injective renaming of resource identities. -/
theorem tick_run_relabel [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ {x y}, f x = f y → x = y) (w : World α) (a : Nat) :
    tick (w.relabel f) (.run a) = (tick w (.run a)).map (World.relabel f) := by
  cases pc : w.program a with
  | none => simp [tick, mapped_program, pc, Except.map]
  | some code =>
    cases code with
    | nil =>
      cases contents : w.bags (.task a) <;>
        simp [tick, mapped_program, mapped_bags, pc, contents, Except.map, relabel_pc]
    | cons op rest =>
      cases op with
      | send q r =>
        by_cases held : r ∈ w.bags (.task a) <;> cases opened : w.mailboxOpen q <;>
          simp [tick, mapped_program, mapped_bags, mapped_open, pc, Op.relabel,
                relabel_mem f inj, held, opened, Except.map, relabel_cancel, relabel_advance f inj]
      | receive q r =>
        by_cases held : r ∈ w.bags (.mailbox q) <;> cases opened : w.mailboxOpen q <;>
          simp [tick, mapped_program, mapped_bags, mapped_open, pc, Op.relabel,
                relabel_mem f inj, held, opened, Except.map, relabel_cancel, relabel_advance f inj]
      | release r =>
        by_cases held : r ∈ w.bags (.task a) <;>
          simp [tick, mapped_program, mapped_bags, pc, Op.relabel,
                relabel_mem f inj, held, Except.map, relabel_advance f inj]

/-- Observe resource effects while allowing an empty task to take its final exit later. -/
structure SameWork (w v : World S) : Prop where
  bags : w.bags = v.bags
  opened : w.mailboxOpen = v.mailboxOpen
  code : ∀ a, (w.program a).getD [] = (v.program a).getD []

theorem SameWork.refl (w : World S) : SameWork w w := ⟨rfl,rfl,fun _ => rfl⟩
theorem SameWork.symm {w v : World S} (h : SameWork w v) : SameWork v w :=
  ⟨h.bags.symm,h.opened.symm,fun a => (h.code a).symm⟩
theorem SameWork.trans {u v w : World S} (uv : SameWork u v) (vw : SameWork v w) : SameWork u w :=
  ⟨uv.bags.trans vw.bags,uv.opened.trans vw.opened,fun a => (uv.code a).trans (vw.code a)⟩

theorem SameWork.instruction {w v : World S} (h : SameWork w v)
    (atJob : w.program a = some (op :: rest)) : v.program a = some (op :: rest) := by
  have eq := h.code a
  cases pc : v.program a with
  | none => simp [atJob, pc] at eq
  | some ops => simpa [atJob, pc] using eq.symm

private theorem SameWork.advance [DecidableEq S] {w v : World S} (h : SameWork w v)
    (a : Nat) (rest : List (Op S)) (src dst : Place) (r : S) :
    SameWork (advance w a rest src dst r) (advance v a rest src dst r) := by
  refine ⟨by simp [Concurrent.advance, h.bags],h.opened,?_⟩
  intro b
  by_cases eq : b = a <;> simp [Concurrent.advance, put, eq, h.code]

private theorem SameWork.cancel {w v : World S} (h : SameWork w v) (a : Nat) :
    SameWork (cancel w a) (cancel v a) := by
  refine ⟨by simp [Concurrent.cancel, h.bags],h.opened,?_⟩
  intro b
  by_cases eq : b = a <;> simp [Concurrent.cancel, put, eq, h.code]

theorem SameWork.step [DecidableEq S] {w v next : World S} (h : SameWork w v)
    (atJob : w.program a = some (op :: rest)) (ran : tick w (.run a) = .ok next) :
    ∃ other, tick v (.run a) = .ok other ∧ SameWork next other := by
  have pc := h.instruction atJob
  cases op with
  | send q r =>
    by_cases held : r ∈ w.bags (.task a) <;> cases opened : w.mailboxOpen q <;>
      simp [tick, atJob, pc, ← h.bags, ← h.opened, held, opened] at ran ⊢
    all_goals subst next
    · exact h.cancel a
    · exact h.advance a _ _ _ _
  | receive q r =>
    by_cases held : r ∈ w.bags (.mailbox q) <;> cases opened : w.mailboxOpen q <;>
      simp [tick, atJob, pc, ← h.bags, ← h.opened, held, opened] at ran ⊢
    all_goals subst next
    · exact h.cancel a
    · exact h.advance a _ _ _ _
    · exact h.cancel a
    · exact h
  | release r =>
    by_cases held : r ∈ w.bags (.task a) <;>
      simp [tick, atJob, pc, ← h.bags, held] at ran ⊢
    subst next
    exact h.advance a _ _ _ _

theorem empty_exit [DecidableEq S] {w : World S} (empty : w.program a = some [])
    (clean : w.bags (.task a) = []) :
    ∃ next, tick w (.run a) = .ok next ∧ SameWork w next := by
  refine ⟨{w with program := put w.program a none},by simp [tick,empty,clean],rfl,rfl,?_⟩
  intro b
  by_cases eq : b = a <;> simp [put,eq,empty]

/-- A selected task can take an instruction, an exit, or a faulting turn. -/
def ready [DecidableEq S] (w : World S) (a : Nat) : Bool :=
  match w.program a with
  | none => false
  | some (.receive q r :: _) => !w.mailboxOpen q || decide (r ∈ w.bags (.mailbox q))
  | some _ => true

def remainingAt : Option (List (Op S)) → Nat
  | none => 0
  | some ops => ops.length + 1

/-- A successful enabled turn consumes at least one instruction or exit, and
    leaves every other task's program unchanged. -/
theorem run_decreases [DecidableEq S] {w next : World S} (can : ready w a = true)
    (ran : tick w (.run a) = .ok next) :
    (∀ b, b ≠ a → next.program b = w.program b) ∧
      remainingAt (next.program a) < remainingAt (w.program a) := by
  cases pc : w.program a with
  | none => simp [ready,pc] at can
  | some code =>
    cases code with
    | nil =>
      cases bag : w.bags (.task a) <;> simp [tick,pc,bag] at ran
      subst next
      exact ⟨fun b different => by simp [put,different], by simp [put,pc,remainingAt]⟩
    | cons op rest =>
      cases op with
      | send q r =>
        by_cases held : r ∈ w.bags (.task a) <;> cases opened : w.mailboxOpen q <;>
          simp [tick,pc,held,opened] at ran <;> subst next
        all_goals exact ⟨fun b different => by simp [advance,cancel,put,different],
          by simp [advance,cancel,put,remainingAt,pc]⟩
      | receive q r =>
        by_cases held : r ∈ w.bags (.mailbox q) <;> cases opened : w.mailboxOpen q <;>
          simp [ready,pc,held,opened] at can <;> simp [tick,pc,held,opened] at ran <;> subst next
        all_goals exact ⟨fun b different => by simp [advance,cancel,put,different],
          by simp [advance,cancel,put,remainingAt,pc]⟩
      | release r =>
        by_cases held : r ∈ w.bags (.task a) <;> simp [tick,pc,held] at ran <;> subst next
        exact ⟨fun b different => by simp [advance,put,different],by simp [advance,put,remainingAt,pc]⟩


namespace Example

private def supply (_ : Unit) := true

/-- The sender starts with its sole resource. A second task receives and releases it. -/
def handoff : World Unit where
  bags p := if p = .task 0 then [()] else []
  program
    | 0 => some [.send 5 ()]
    | 1 => some [.receive 5 (), .release ()]
    | _ => none
  mailboxOpen _ := true

theorem handoff_valid : Valid supply handoff := by
  refine ⟨⟨fun _ => some (.task 0), ?_, by simp [supply]⟩, ?_, by simp [handoff]⟩
  · intro r p
    cases r
    by_cases h : p = .task 0 <;> simp_all [handoff, eq_comm]
  · intro a
    match a with
    | 0 | 1 | _ + 2 => rfl

private def inspect (events : List (Event Unit)) (p : Place) : Option (List Unit) :=
  (run handoff events).toOption.map (fun w => w.bags p)

-- Cancelling the sender before and after acceptance reaches two different custodians.
example : inspect [.cancelTask 0] .cleanup = some [()] := rfl
example : inspect [.run 0, .cancelTask 0] (.mailbox 5) = some [()] := rfl
-- Queue shutdown releases a queued value. After receive, worker shutdown owns cleanup.
example : inspect [.run 0, .closeMailbox 5] .cleanup = some [()] := rfl
example : inspect [.run 0, .run 1, .closeMailbox 5] (.task 1) = some [()] := rfl
example : inspect [.run 0, .run 1, .cancelTask 1] .cleanup = some [()] := rfl
-- Normal path. Even two completion notifications yield just one terminal receipt.
example : inspect [.run 1, .run 0, .run 1, .run 1, .completeCleanup (), .completeCleanup ()]
    .finished = some [()] := rfl

private def doubleSend : World Unit :=
  { handoff with program := put handoff.program 0 (some [.send 5 (), .send 5 ()]) }

example : accepts [()] [.send 5 (), .send 5 ()] = false := rfl
example : run doubleSend [.run 0, .run 0] = .error .staleHandle := rfl
example : accepts [()] ([] : List (Op Unit)) = false := rfl
example : run { handoff with program := put handoff.program 0 (some []) } [.run 0] =
    .error .leakedAtExit := rfl

end Example

end Vive.Concurrent
