import Vive.Resource
import Vive.Concurrent

/-!
A task group consumes named local slots. Its programs refer to parameters by
position, including before the caller has allocated any resource IDs. Launch
clears those slots and instantiates the programs with the actual fresh IDs.
The parent frame is suspended while the scheduler runs. Completed cleanup
can be collected into its ordinary receipt log.

The available scheduler has one terminal operation, so only automatic-disposal
policies can cross this boundary. Its mailbox is a selective bag. Completion
of asynchronous cleanup is an external event.
-/
namespace Vive.Transfer

open Vive.Resource
open Vive.Concurrent (World Place)

abbrev Jobs (n : Nat) := List (List (Concurrent.Op (Fin n)))

/-- Bind each named slot once. Clearing before checking the remaining names
    rules out both duplicate arguments and reuse of a previously consumed slot. -/
def canTake : List Nat → Shape → Bool
  | [], _ => true
  | i :: rest, s => s[i]? == some (some .auto) && canTake rest (s.set i none)

/-- The data movement itself trusts the policy checker. -/
def detach : List Nat → Slots Owner → Option (Slots Owner × List Nat)
  | [], s => some (s, [])
  | i :: rest, s => do
    let some value ← s[i]? | none
    let (frame, ids) ← detach rest (s.set i none)
    return (frame, value.id :: ids)

/-- The type checker knows only formal arguments. The first task owns them on entry. -/
def checkJobs (jobs : Jobs n) : Bool :=
  let args := List.finRange n
  match jobs with
  | [] => args.isEmpty
  | first :: others => Concurrent.accepts args first && others.all (Concurrent.accepts [])

private def resolve (ids : List Nat) (i : Fin n) : Nat := ids[i.val]?.getD 0

def workers (ids : List Nat) (jobs : Jobs n) : World Nat where
  bags p := if p = .task 0 then ids else []
  program a := jobs[a]?.map (List.map (Concurrent.Op.relabel (resolve ids)))
  mailboxOpen _ := true

/-- Resolve formal arguments before or after renaming the concrete resource IDs. -/
theorem workers_relabel (ids : List Nat) (jobs : Jobs n) (len : ids.length = n) (f : Nat → Nat) :
    (workers ids jobs).relabel f = workers (ids.map f) jobs := by
  have atName (i : Fin n) : resolve (ids.map f) i = f (resolve ids i) := by
    have hi : i.val < ids.length := len ▸ i.isLt
    simp [resolve, hi]
  have onOp (o : Concurrent.Op (Fin n)) :
      (o.relabel (resolve ids)).relabel f = o.relabel (resolve (ids.map f)) := by
    cases o <;> simp [Concurrent.Op.relabel, atName]
  unfold workers Concurrent.World.relabel
  congr 1
  · funext p
    by_cases h : p = .task 0 <;> simp [h]
  · funext a
    change (jobs[a]?.map (List.map (Concurrent.Op.relabel (resolve ids)))).map
        (List.map (Concurrent.Op.relabel f)) =
      jobs[a]?.map (List.map (Concurrent.Op.relabel (resolve (ids.map f))))
    cases found : jobs[a]? with
    | none => simp [found]
    | some ops =>
      change some ((ops.map (Concurrent.Op.relabel (resolve ids))).map (Concurrent.Op.relabel f)) =
        some (ops.map (Concurrent.Op.relabel (resolve (ids.map f))))
      apply congrArg some
      rw [List.map_map]
      exact List.map_congr_left (fun o _ => onOp o)

structure Group where
  parent : Machine
  args : List Nat
  tasks : World Nat
  workerCount : Nat

def launch (m : Machine) (slots : List Nat) (jobs : Jobs slots.length) : Option Group := do
  let (frame, ids) ← detach slots m.slots
  return ⟨{ m with slots := frame }, ids, workers ids jobs, jobs.length⟩

private def retained (m : Machine) := liveIds m.slots ++ m.receipts.map Receipt.id

private theorem detach_sound (indices : List Nat) (s : Slots Owner)
    (ok : canTake indices (shape s) = true) :
    ∃ frame ids, detach indices s = some (frame, ids) ∧ ids.length = indices.length ∧
      (ids ++ liveIds frame).Perm (liveIds s) ∧
      ∀ r ∈ ids, some ⟨r, Policy.auto⟩ ∈ s := by
  induction indices generalizing s with
  | nil => exact ⟨s, [], rfl, rfl, .rfl, by simp⟩
  | cons i is ih =>
    have ok' := Bool.and_eq_true_iff.mp ok
    have access : s[i]?.map (Option.map Owner.policy) = some (some .auto) := by
      simpa [shape] using ok'.1
    cases h : s[i]? with
    | none => simp [h] at access
    | some v =>
      cases v with
      | none => simp [h] at access
      | some o =>
        obtain ⟨f, ids, take, len, part, policies⟩ := ih (s.set i none) (by simpa [shape] using ok'.2)
        refine ⟨f, o.id :: ids, by simp [detach, h, take], by simp [len], (part.cons o.id).trans (clear_perm h).symm, ?_⟩
        intro r member
        rcases List.mem_cons.mp member with eq | tail
        · obtain rfl := eq
          have policy : o.policy = .auto := by simpa [h] using access
          simpa [← policy] using List.mem_of_getElem? h
        · exact (List.mem_or_eq_of_mem_set (policies r tail)).resolve_right (by simp)

private theorem count_nodup [DecidableEq α] {xs : List α} (h : xs.Nodup) (v : α) :
    xs.count v = if v ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp h
    by_cases eq : a = v
    · subst a; simp [List.count_cons, absent, ih nodup]
    · simp [List.count_cons, eq, Ne.symm eq, ih nodup]

private theorem checked_rename [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ {x y}, f x = f y → x = y) (own : List α) (ops : List (Concurrent.Op α)) :
    Concurrent.accepts (own.map f) (ops.map (Concurrent.Op.relabel f)) = Concurrent.accepts own ops := by
  induction ops generalizing own with
  | nil => cases own <;> rfl
  | cons op ops ih =>
    cases op with
    | send _ x | release x =>
      simp [Concurrent.accepts, Concurrent.Op.relabel, Concurrent.relabel_mem f inj,
        Concurrent.relabel_erase f inj, ih]
    | receive q x =>
      simp only [List.map_cons, Concurrent.Op.relabel, Concurrent.accepts, Concurrent.relabel_mem f inj]
      rw [← List.map_cons, ih]

private theorem names_injective {ids : List Nat} (len : ids.length = n) (unique : ids.Nodup) :
    ∀ {x y : Fin n}, resolve ids x = resolve ids y → x = y := by
  intro x y eq
  have hx : x.val < ids.length := len ▸ x.isLt
  have hy : y.val < ids.length := len ▸ y.isLt
  have same : ids[x.val] = ids[y.val] := by simpa [resolve, hx, hy] using eq
  have pairs := List.pairwise_iff_getElem.mp unique
  apply Fin.ext
  by_cases eq : x.val = y.val
  · exact eq
  · rcases Nat.lt_or_gt_of_ne eq with less | greater
    · exact False.elim (pairs _ _ hx hy less same)
    · exact False.elim (pairs _ _ hy hx greater same.symm)

private theorem names_eq {ids : List Nat} (len : ids.length = n) :
    (List.finRange n).map (resolve ids) = ids := by
  apply List.ext_getElem
  · simp [len]
  · intro i h _
    have hi : i < ids.length := by simpa [len] using h
    simp [List.finRange, resolve, hi]

private theorem jobs_at (jobs : Jobs n) (ok : checkJobs jobs = true) (a : Nat) :
    Concurrent.accepts (if a = 0 then List.finRange n else []) (jobs[a]?.getD []) = true := by
  cases jobs with
  | nil => cases a <;> simp_all [checkJobs, Concurrent.accepts]
  | cons first rest =>
    obtain ⟨firstOK, restOK⟩ := Bool.and_eq_true_iff.mp ok
    cases a with
    | zero => simpa using firstOK
    | succ i =>
      cases get : rest[i]? with
      | none => simp [get, Concurrent.accepts]
      | some p => simpa [get] using List.all_eq_true.mp restOK p (List.mem_of_getElem? get)

/-- Checking the formal jobs once suffices for any distinct runtime identities. -/
theorem workers_valid {ids : List Nat} {jobs : Jobs n} (len : ids.length = n)
    (unique : ids.Nodup) (typed : checkJobs jobs = true) :
    Concurrent.Valid (fun r => decide (r ∈ ids)) (workers ids jobs) := by
  refine ⟨⟨fun r => if r ∈ ids then some (.task 0) else none, ?_, ?_⟩, ?_, by simp [workers]⟩
  · intro r p
    have h := count_nodup unique r
    by_cases member : r ∈ ids <;> by_cases place : p = .task 0 <;>
      simp [workers, h, member, place, eq_comm]
  · intro r
    by_cases member : r ∈ ids <;> simp [member]
  · intro a
    have h := jobs_at jobs typed a
    rw [← checked_rename (resolve ids) (names_injective len unique)] at h
    by_cases ha : a = 0
    · subst a
      cases hs : jobs[0]? <;> simpa [workers, hs, names_eq len] using h
    · cases hs : jobs[a]? <;> simpa [workers, ha, hs] using h

structure Valid (g : Group) : Prop where
  split : (g.args ++ retained g.parent).Perm (List.range g.parent.nextId)
  workers : Concurrent.Valid (fun r => decide (r ∈ g.args)) g.tasks
  finite : ∀ a, g.workerCount ≤ a → g.tasks.program a = none

theorem launch_sound (m : Machine) (slots : List Nat) (jobs : Jobs slots.length)
    (localOK : Resource.Accounted m) (admitted : canTake slots (shape m.slots) = true)
    (typed : checkJobs jobs = true) :
    ∃ g, launch m slots jobs = some g ∧ Valid g := by
  obtain ⟨f, ids, det, len, part, _⟩ := detach_sound slots m.slots admitted
  let frame := { m with slots := f }
  have split : (ids ++ retained frame).Perm (List.range frame.nextId) := by
    simpa [frame, retained, List.append_assoc] using
      (part.append_right (m.receipts.map Receipt.id)).trans localOK
  have full := split.nodup_iff.mpr List.nodup_range
  refine ⟨⟨frame, ids, workers ids jobs, jobs.length⟩, by simp [launch, det, frame], split, ?_, ?_⟩
  · exact workers_valid len (List.pairwise_append.mp full).1 typed
  · intro a ha
    simp [workers, List.getElem?_eq_none (by exact ha : jobs.length ≤ a)]

/-- A worker terminal event may dispose each captured ID, including after a
    normal return. Its actual owner in the caller authorizes that action. -/
theorem launch_policies {m : Machine} {slots : List Nat} {jobs : Jobs slots.length}
    (admitted : canTake slots (shape m.slots) = true) (started : launch m slots jobs = some g) :
    ∀ r ∈ g.args, some ⟨r, Policy.auto⟩ ∈ m.slots := by
  obtain ⟨_, _, det, _, _, policies⟩ := detach_sound slots m.slots admitted
  simp [launch, det] at started
  subst g
  exact policies

/-- The scheduler may interleave send, receive, cancellation, mailbox shutdown
    and cleanup completion arbitrarily. The original source allocation counter
    still governs the joint ledger. -/
theorem all_schedules (m : Machine) (slots : List Nat) (jobs : Jobs slots.length)
    (localOK : Resource.Accounted m) (admitted : canTake slots (shape m.slots) = true)
    (typed : checkJobs jobs = true) (schedule : List (Concurrent.Event Nat)) :
    ∃ g w, launch m slots jobs = some g ∧ Concurrent.run g.tasks schedule = .ok w ∧
      Valid {g with tasks := w} := by
  obtain ⟨g, entry, h⟩ := launch_sound m slots jobs localOK admitted typed
  obtain ⟨w, ran, done⟩ := Concurrent.all_schedules h.workers schedule
  exact ⟨g, w, entry, ran, h.split, done, fun a ha => Concurrent.program_stays_absent (h.finite a ha) ran⟩

/-- Parent holdings include its previously finished obligations. All concurrent
    locations, including pending cleanup and completed receipts, remain distinct. -/
inductive Holder where
  | parent
  | concurrent (place : Place)
  deriving DecidableEq, Repr

def Group.inventory (g : Group) : Holder → List Nat
  | .parent => retained g.parent
  | .concurrent p => g.tasks.bags p

/-- Every allocation ever made by the source machine occurs exactly once in the
    *actual* inventories. Nothing outside that supply has an occurrence. -/
theorem exact_custody {g : Group} (good : Valid g) :
    ∃ holder : Nat → Option Holder,
      (∀ r p, (g.inventory p).count r = if holder r = some p then 1 else 0) ∧
      ∀ r, (holder r).isSome = decide (r < g.parent.nextId) := by
  obtain ⟨remote, rep, supply⟩ := good.workers.accounted
  have nd := good.split.nodup_iff.mpr List.nodup_range
  obtain ⟨_, parents, apart⟩ := List.pairwise_append.mp nd
  have covers (r : Nat) : (r ∈ g.args ∨ r ∈ retained g.parent) ↔ r < g.parent.nextId := by
    simpa using (good.split.mem_iff (a := r))
  have parentOnly (r : Nat) (here : r ∈ retained g.parent) : remote r = none := by
    have absent : r ∉ g.args := fun both => apart r both r here rfl
    have h := supply r
    cases hr : remote r <;> simp_all
  let holder r := if r ∈ retained g.parent then some Holder.parent else
    (remote r).map Holder.concurrent
  refine ⟨holder, ?_, ?_⟩
  · intro r p
    cases p with
    | parent =>
      simp only [Group.inventory, count_nodup parents]
      by_cases h : r ∈ retained g.parent <;> cases hr : remote r <;> simp [holder, h, hr]
    | concurrent place =>
      simp only [Group.inventory, rep r place]
      by_cases h : r ∈ retained g.parent
      · simp [holder, h, parentOnly r h]
      · cases hr : remote r <;> simp [holder, h, hr]
  · intro r
    by_cases here : r ∈ retained g.parent
    · have issued := (covers r).mp (.inr here)
      simp [holder, here, issued]
    · have e : r ∈ g.args ↔ r < g.parent.nextId := by simpa [here] using covers r
      have h := supply r
      cases hr : remote r <;> simpa [holder, here, hr, e] using (by simpa [hr, e] using h)

private theorem finished_perm {g : Group} (good : Valid g)
    (allDone : ∀ r ∈ g.args, r ∈ g.tasks.bags .finished) :
    (g.tasks.bags .finished).Perm g.args := by
  obtain ⟨owner, rep, supply⟩ := good.workers.accounted
  have nd := (List.pairwise_append.mp (good.split.nodup_iff.mpr List.nodup_range)).1
  apply List.perm_iff_count.mpr
  intro r
  rw [count_nodup nd]
  by_cases captured : r ∈ g.args
  · have pos := List.count_pos_iff.mpr (allDone r captured)
    have maxOne := Concurrent.count_le_one good.workers r .finished
    simp [captured]
    omega
  · have h := supply r
    have noneHeld : owner r = none := by cases hr : owner r <;> simp_all
    simp [rep r .finished, noneHeld, captured]

/-- Receipts come from the scheduler's observed terminal log. Pending cleanup
    cannot be collected. A completed collection consumes its task group. -/
def collect (g : Group) : Option Machine :=
  if (List.range g.workerCount).all (fun i => (g.tasks.program i).isNone) &&
      g.args.all (fun r => decide (r ∈ g.tasks.bags .finished)) then
    some {g.parent with receipts :=
      (g.tasks.bags .finished).map (fun r => ⟨r, Terminal.dispose⟩) ++ g.parent.receipts}
  else none

theorem collect_sound {g : Group} (good : Valid g) (out : collect g = some m) :
    Resource.Accounted m ∧ m.slots = g.parent.slots ∧ m.nextId = g.parent.nextId := by
  unfold collect at out
  split at out
  next test =>
    obtain rfl := Option.some.inj out
    have perm := finished_perm good (by simpa [List.all_eq_true] using (Bool.and_eq_true_iff.mp test).2)
    refine ⟨?_, rfl, rfl⟩
    unfold Resource.Accounted
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id_fun']
    let locals := liveIds g.parent.slots
    let log := g.parent.receipts.map Receipt.id
    let finished := g.tasks.bags .finished
    change (locals ++ (finished ++ log)).Perm (List.range g.parent.nextId)
    have reorder : (locals ++ (finished ++ log)).Perm (finished ++ (locals ++ log)) := by
      simpa [List.append_assoc] using (List.perm_append_comm (l₁ := locals) (l₂ := finished)).append_right log
    exact (reorder.trans (perm.append_right _)).trans good.split
  next => contradiction

/-- Joining cannot strand a second receiver blocked on an already disposed
    resource. All workers have exited and all nonterminal inventories are empty. -/
theorem collect_quiescent {g : Group} (good : Valid g) (out : collect g = some m) :
    (∀ a, g.tasks.program a = none) ∧ (∀ p, p ≠ .finished → g.tasks.bags p = []) := by
  unfold collect at out
  split at out
  next test =>
    obtain ⟨halted, allDone⟩ := Bool.and_eq_true_iff.mp test
    refine ⟨?_, ?_⟩
    · intro a
      by_cases bound : a < g.workerCount
      · simpa using List.all_eq_true.mp halted a (List.mem_range.mpr bound)
      · exact good.finite a (Nat.le_of_not_lt bound)
    · intro p live
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r member
      obtain ⟨holder, rep, supply⟩ := good.workers.accounted
      have positive := List.count_pos_iff.mpr member
      have h := supply r
      have captured : r ∈ g.args := by
        cases whereAt : holder r with
        | none => simp [rep r p, whereAt] at positive
        | some _ => simpa [whereAt] using h.symm
      have done : r ∈ g.tasks.bags .finished := by simpa using List.all_eq_true.mp allDone r captured
      exact live (Concurrent.exclusive good.workers member done)
  next => contradiction

/-- A lexical fragment prepares the arguments and can itself fail or be
    cancelled on any syntax node, including either side of a move. -/
inductive Outcome where
  | localExit (kind : ExitKind) (parent : Machine)
  | running (group : Group)

def run (m : Machine) (prepare : Program) (slots : List Nat) (jobs : Jobs slots.length)
    (choose : Oracle) (events : List (Concurrent.Event Nat)) : Option Outcome := do
  let (k, p) ← Resource.run prepare m choose
  match k with
  | .normal =>
    let g ← launch p slots jobs
    let w ← (Concurrent.run g.tasks events).toOption
    return .running {g with tasks := w}
  | .failure | .cancel => return .localExit k p

def post (slots : List Nat) : Post
  | .normal => canTake slots
  | _ => fun _ => true

def Outcome.valid : Outcome → Prop
  | .localExit _ p => Resource.Accounted p
  | .running g => Valid g

/-- The source checker uses lexical slots and task formal arguments. This
    theorem covers *every* accepted preparation, oracle, and finite schedule. -/
theorem run_sound (m : Machine) (prepare : Program) (slots : List Nat) (jobs : Jobs slots.length)
    (hw : Resource.Accounted m) (localOK : Resource.check prepare (shape m.slots) (post slots) = true)
    (jobsOK : checkJobs jobs = true) (choose : Oracle) (events : List (Concurrent.Event Nat)) :
    ∃ out, run m prepare slots jobs choose events = some out ∧ out.valid := by
  obtain ⟨k, p, prep, accounted, cont⟩ := Resource.check_sound prepare m (post slots) choose 1 localOK hw
  cases k with
  | cancel => exact ⟨.localExit .cancel p, by simp [run, prep], accounted⟩
  | failure => exact ⟨.localExit .failure p, by simp [run, prep], accounted⟩
  | normal =>
    obtain ⟨g, w, start, ran, valid⟩ := all_schedules p slots jobs accounted cont jobsOK events
    exact ⟨.running {g with tasks := w}, by simp [run, prep, start, ran, Except.toOption], valid⟩

namespace Examples

-- An older transaction remains in the parent. The child's handle is acquired
-- inside a nested scope, moved outward, and handed off through formal argument 0.
private def parent := (({} : Machine).enter (some .mustFinish)).enter none
private def acquire : Program := .scope (some .auto) (.act (.move 0 1))
private def relay : Jobs 1 := [[.send 7 0], [.receive 7 0, .release 0]]
private def go (jobs : Jobs 1) (events : List (Concurrent.Event Nat)) : Option Group := do
  let .running g ← run parent acquire [0] jobs (fun _ => .left) events | none
  pure g

example : Resource.check acquire (shape parent.slots) (post [0]) && checkJobs relay := rfl

-- A cancellation immediately after the sender deposited the handle cannot
-- take it back. Identity 1 has left slot 0; transaction 0 remains in slot 1.
example : (go relay [.run 0, .cancelTask 0]).map
    (fun g => (g.parent.slots, g.tasks.bags (.mailbox 7), g.tasks.bags .cleanup)) =
    some ([none, some ⟨0, .mustFinish⟩], [1], []) := rfl

private def cancelled : List (Concurrent.Event Nat) :=
  [.run 0, .cancelTask 0, .closeMailbox 7, .run 1]

-- Both tasks are gone, but the asynchronous disposal is still outstanding.
example : ((go relay cancelled).bind collect).isNone := rfl

-- After observing disposal, the original transaction can still commit locally.
example : ((go relay (cancelled ++ [.completeCleanup 1, .completeCleanup 1])).bind collect |>.bind
    (fun m => m.exec (.finish 1)) |>.map Machine.receipts) =
    some [⟨0, .finish⟩, ⟨1, .dispose⟩] := rfl

-- Adding a competing receiver is locally well typed. It stays blocked even
-- after the other receiver has disposed the only message and exited.
private def competing : Jobs 1 := relay ++ [[.receive 7 0, .release 0]]
private def delivered : List (Concurrent.Event Nat) :=
  [.run 0, .run 0, .run 1, .run 1, .run 1, .completeCleanup 1, .run 2]

example : checkJobs competing := rfl
example : (go competing delivered).map (fun g => (g.tasks.bags .finished, (collect g).isNone)) =
    some ([1], true) := rfl
example : ((go competing (delivered ++ [.cancelTask 2])).bind collect |>.map Machine.receipts) =
    some [⟨1, .dispose⟩] := rfl

-- Sending the same formal owner twice and binding one source slot twice are
-- separate bugs caught by the task checker and local source checker.
example : checkJobs ([[.send 7 0, .send 8 0]] : Jobs 1) = false := rfl
example : canTake [0, 0] [some .auto] = false := rfl

-- Raw launch accepts a transaction and the raw scheduler creates a dispose
-- receipt. The resource policy forbids that action on normal exit. A
-- count-only conservation property would miss this bug.
private def txn := ({} : Machine).enter (some .mustFinish)
example : canTake [0] (shape txn.slots) = false ∧ (txn.pop .normal).isNone := ⟨rfl, rfl⟩
example : ((run txn .skip [0] ([[.release 0]] : Jobs 1) (fun _ => .left) [.run 0, .run 0, .completeCleanup 0]).bind
    (fun out => match out with | .running g => collect g | .localExit .. => none) |>.map Machine.receipts) =
    some [⟨0, .dispose⟩] := rfl

end Examples
end Vive.Transfer
