import Vive.Channel
import Vive.Protocol

/-! A finite network of single-producer, single-consumer FIFO channels. Each
    task has a straight-line send/receive script and each FIFO has one slot.
    Initially both ends are open and I/O succeeds. The scheduler chooses a task.
    The global certificate is one complete interleaving, checked by replaying
    the same blocking operations used by the common channel library. -/
namespace Vive.Deadlock

open Protocol (Kind Value)

inductive Cmd (channels : Nat) where
  | send (channel : Fin channels) (v : Value)
  | recv (channel : Fin channels) (k : Kind)
  deriving DecidableEq, Repr

def Cmd.channel : Cmd c → Fin c
  | .send ch _ | .recv ch _ => ch

structure Network (tasks channels : Nat) where
  tx : Fin channels → Fin tasks
  rx : Fin channels → Fin tasks
  payload : Fin channels → Kind
  script : Fin tasks → List (Cmd channels)

structure World (tasks channels : Nat) where
  todo : Fin tasks → List (Cmd channels)
  fifo : Fin channels → Channel.Queue

def start (p : Network t c) : World t c := ⟨p.script, fun _ => {}⟩

def owns (p : Network t c) (i : Fin t) : Cmd c → Bool
  | .send ch v => i == p.tx ch && v.kind == p.payload ch
  | .recv ch k => i == p.rx ch && k == p.payload ch

def Typed (p : Network t c) (w : World t c) := ∀ i a, a ∈ w.todo i → owns p i a = true

def typed (p : Network t c) := (List.ofFn fun i => (p.script i).all (owns p i)).all id

private def commit (op : Channel.Op) (owner : Channel.Rights) (q : Channel.Queue) : Option Channel.Queue :=
  match Channel.raw 1 op ⟨owner, none, .ok⟩ q true with
  | some (.next true _ after) => some after
  | _ => none

/-- `.wait` leaves the task at its head. Successful sends and receives advance
    the real queue, including its sent and received payload histories. -/
def perform (a : Cmd c) (q : Channel.Queue) : Option Channel.Queue :=
  match a with
  | .send _ v => commit (.send true v) .sender q
  | .recv _ k => commit (.recv true k) .receiver q

private def put [DecidableEq α] (f : α → β) (i : α) (x : β) : α → β := fun j => if j = i then x else f j

private theorem put_comm [DecidableEq α] (f : α → β) (ni : i ≠ j) (x y : β) :
    put (put f i x) j y = put (put f j y) i x := by
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> simp_all [put]

def advance (w : World t c) (i : Fin t) (ch : Fin c) (tail : List (Cmd c)) (q : Channel.Queue) : World t c :=
  ⟨put w.todo i tail, put w.fifo ch q⟩

def fire (w : World t c) (i : Fin t) : Option (World t c) := do
  let a :: tail := w.todo i | none
  return advance w i a.channel tail (← perform a (w.fifo a.channel))

inductive Step : World t c → World t c → Prop where
  | run {w : World t c} {i a tail q} (head : w.todo i = a :: tail)
      (did : perform a (w.fifo a.channel) = some q) : Step w (advance w i a.channel tail q)

private theorem fire_iff {w v : World t c} : (∃ i, fire w i = some v) ↔ Step w v := by
  constructor
  · rintro ⟨i, ran⟩
    cases h : w.todo i with
    | nil => simp [fire, h] at ran
    | cons a tail =>
      cases eff : perform a (w.fifo a.channel) with
      | none => simp [fire, h, eff] at ran
      | some q => simp [fire, h, eff] at ran; exact ran ▸ Step.run h eff
  · rintro h
    cases h with
    | @run i a tail q head did => exact ⟨i, by simp [fire, head, did]⟩

def finished (w : World t c) := (List.ofFn w.todo).all List.isEmpty && (List.ofFn w.fifo).all (·.pending.isEmpty)

def replay (w : World t c) : List (Fin t) → Option (World t c)
  | [] => some w
  | i :: rest => (fire w i).bind (replay · rest)

def certificate (p : Network t c) (order : List (Fin t)) :=
  typed p && (replay (start p) order).any finished

inductive Reach : World t c → World t c → Prop where
  | nil (w) : Reach w w
  | cons : Step w v → Reach v u → Reach w u

private theorem typed_start (p : Network t c) (ok : typed p = true) : Typed p (start p) := by
  intro i a mem
  have accept : (p.script i).all (owns p i) = true :=
    List.all_eq_true.mp ok _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact List.all_eq_true.mp accept a mem

private theorem preserved (typed : Typed p w) (step : Step w v) : Typed p v := by
  cases step with
  | @run i a tail q head _ =>
    intro j b mem
    by_cases eq : j = i
    · subst j
      apply typed i b
      rw [head]
      exact .tail _ (by simpa [advance, put] using mem)
    · exact typed j b (by simpa [advance, put, eq] using mem)

private theorem sends_to_empty {ch : Fin c} (h : perform (.send ch v) q = some q') : q.pending = [] := by
  cases q with
  | mk ends pending sent received discarded =>
    cases ends with
    | mk tx rx => cases tx <;> cases rx <;> cases pending <;>
        simp [perform, commit, Channel.raw, Channel.Rights.sender] at h ⊢ <;> contradiction

private theorem receives_nonempty {ch : Fin c} (h : perform (.recv ch k) q = some q') : q.pending ≠ [] := by
  intro empty
  cases q with
  | mk ends pending sent received discarded =>
    cases ends with
    | mk tx rx => cases tx <;> cases rx <;> simp_all [perform, commit, Channel.raw, Channel.Rights.receiver] <;> contradiction

private theorem separate {p : Network t c} {w : World t c} {i j : Fin t} {a b : Cmd c}
    (authA : owns p i a = true) (authB : owns p j b = true) (ne : i ≠ j)
    (da : perform a (w.fifo a.channel) = some qa) (db : perform b (w.fifo b.channel) = some qb) :
    a.channel ≠ b.channel := by
  cases a <;> cases b with
  | send ch v | recv ch k =>
    intro same
    change _ = ch at same
    subst ch
    simp [owns] at authA authB
    first | exact ne (authA.1.trans authB.1.symm)
          | exact receives_nonempty db (sends_to_empty da)
          | exact receives_nonempty da (sends_to_empty db)

/-- Two distinct enabled tasks must touch different FIFOs. Their transitions
    commute, including diagnostic sent and received histories. -/
theorem diamond (typed : Typed p w) (one : Step w x) (two : Step w y) :
    x = y ∨ ∃ z, Step x z ∧ Step y z := by
  cases one with
  | @run i a tail qa ha da =>
    cases two with
    | @run j b rest qb hb db =>
      by_cases same : i = j
      · subst j
        obtain ⟨rfl,rfl⟩ := List.cons.inj (ha.symm.trans hb)
        cases da.symm.trans db
        exact .inl rfl
      · have sep := separate (typed i a (by rw [ha]; simp)) (typed j b (by rw [hb]; simp)) same da db
        let z := advance (advance w i a.channel tail qa) j b.channel rest qb
        refine .inr ⟨z, .run (i := j) (a := b) (by simp [advance, put, Ne.symm same, hb])
          (by simpa [advance, put, Ne.symm sep] using db), ?_⟩
        have other : Step (advance w j b.channel rest qb) (advance (advance w j b.channel rest qb) i a.channel tail qa) :=
          .run (i := i) (a := a) (by simp [advance, put, same, ha]) (by simpa [advance, put, sep] using da)
        simpa [z, advance, put_comm w.todo same tail rest, put_comm w.fifo sep qa qb] using other

private theorem strip (typed : Typed p w) (route : Reach w u) (one : Step w x) :
    ∃ z, Reach x z ∧ (z = u ∨ Step u z) := by
  induction route generalizing x with
  | nil => exact ⟨x, .nil x, .inr one⟩
  | cons head _ ih =>
    rcases diamond typed one head with rfl | ⟨meet, left, right⟩
    · exact ⟨_, ‹Reach _ _›, .inl rfl⟩
    · obtain ⟨z, route', edge⟩ := ih (preserved typed head) right
      exact ⟨z, .cons left route', edge⟩

private theorem terminal (done_ : finished w = true) (step : Step w v) : False := by
  cases step with
  | @run i a tail q head _ =>
    have empty := List.all_eq_true.mp (Bool.and_eq_true_iff.mp done_).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simp [head] at empty

private theorem route_survives (typed : Typed p w) (done_ : finished u = true)
    (route : Reach w u) (run : Reach w v) : Reach v u := by
  induction run with
  | nil => exact route
  | cons head _ ih =>
    obtain ⟨z, path, eq | move⟩ := strip typed route head
    · exact ih (preserved typed head) (eq ▸ path)
    · exact False.elim (terminal done_ move)

private theorem replay_reaches (order : List (Fin t)) {w v : World t c} (ran : replay w order = some v) : Reach w v := by
  induction order generalizing w with
  | nil => cases ran; exact .nil _
  | cons i rest ih =>
    cases one : fire w i with
    | none => simp [replay,one] at ran
    | some next => exact .cons (fire_iff.mp ⟨i,one⟩) (ih (by simpa [replay,one] using ran))

/-- One complete linear extension witnesses a drained final state. Every
    other reachable state can still reach that identical FIFO history. -/
theorem certificate_complete (p : Network t c) (order : List (Fin t)) (ok : certificate p order = true) :
    ∃ z, replay (start p) order = some z ∧ finished z = true ∧ ∀ w, Reach (start p) w → Reach w z := by
  obtain ⟨local_, ok⟩ := Bool.and_eq_true_iff.mp ok
  cases ran : replay (start p) order with
  | none => simp [ran] at ok
  | some z =>
    have done_ : finished z = true := by simpa [ran] using ok
    exact ⟨z, rfl, done_, fun _ run => route_survives (typed_start p local_) done_ (replay_reaches order ran) run⟩

theorem global_progress (p : Network t c) (order : List (Fin t)) (ok : certificate p order = true)
    (run : Reach (start p) w) (incomplete : finished w = false) : ∃ v, Step w v := by
  obtain ⟨z, _, done_, future⟩ := certificate_complete p order ok
  cases future _ run with
  | nil => simp_all
  | cons one _ => exact ⟨_, one⟩

def remaining (w : World t c) := (List.ofFn fun i => (w.todo i).length).sum

private theorem sum_decreases (f g : Fin t → Nat) (i : Fin t) (diff : f i = g i + 1)
    (same : ∀ j, j ≠ i → f j = g j) : (List.ofFn f).sum = (List.ofFn g).sum + 1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons]
    cases i using Fin.cases with
    | zero =>
      have tail : (fun j : Fin t => f j.succ) = (fun j => g j.succ) := funext fun j => same _ j.succ_ne_zero
      rw [tail, diff]
      omega
    | succ i =>
      have head := same 0 i.succ_ne_zero.symm
      have tail := ih (fun j => f j.succ) (fun j => g j.succ) i diff
        (fun j ne => same _ (fun eq => ne (Fin.succ_inj.mp eq)))
      omega

theorem step_consumes_one (st : Step w v) : remaining w = remaining v + 1 := by
  cases st with
  | @run i a tail q head _ =>
    apply sum_decreases _ _ i
    · simp [advance, put, head]
    · intro j ne
      simp [advance, put, ne]

private def choose (w : World t c) : Option (Fin t × World t c) :=
  (List.ofFn (id : Fin t → Fin t)).findSome? fun i => (fire w i).map (i, ·)

private theorem choice {w : World t c} (picked : choose w = some (i,v)) : fire w i = some v := by
  obtain ⟨j, _, got⟩ := List.exists_of_findSome?_eq_some picked
  cases hw : fire w j with
  | none => simp [hw] at got
  | some x => obtain ⟨rfl,rfl⟩ := (by simpa [hw] using got : j = i ∧ x = v); exact hw

private theorem choice_exists (st : Step w v) : ∃ i x, choose w = some (i,x) := by
  obtain ⟨i,ran⟩ := fire_iff.mpr st
  cases hw : choose w with
  | some pair => exact ⟨pair.1, pair.2, rfl⟩
  | none =>
    have empty := List.findSome?_eq_none_iff.mp hw i (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simp [ran] at empty

/-- Pick the first ready task. At most the number of instructions in the
    program need execute. No alternate interleavings are enumerated. -/
private def discover (w : World t c) : Nat → Option (List (Fin t))
  | 0 => if finished w then some [] else none
  | n+1 => if finished w then some [] else do
    let (i,v) ← choose w
    return i :: (← discover v n)

def infer (p : Network t c) : Option (List (Fin t)) :=
  if typed p then discover (start p) (remaining (start p)) else none

private theorem discover_sound {w : World t c} (found : discover w fuel = some order) :
    ∃ z, replay w order = some z ∧ finished z = true := by
  induction fuel generalizing w order with
  | zero =>
    cases done_ : finished w <;> simp [discover,done_] at found
    subst order; exact ⟨w,rfl,done_⟩
  | succ n ih =>
    cases done_ : finished w with
    | true => simp [discover,done_] at found; subst order; exact ⟨w,rfl,done_⟩
    | false =>
      cases select : choose w with
      | none => simp [discover,done_,select] at found
      | some pair =>
        obtain ⟨i,v⟩ := pair
        cases rest : discover v n with
        | none => simp [discover,done_,select,rest] at found
        | some es =>
          simp [discover,done_,select,rest] at found
          subst order
          obtain ⟨z,route,ok⟩ := ih rest
          exact ⟨z, by simp [replay,choice select,route],ok⟩

private theorem unfinished_moves (route : Reach w z) (done_ : finished z = true) (left : finished w = false) :
    ∃ v, Step w v := by cases route with | nil => simp_all | cons st _ => exact ⟨_, st⟩

private theorem discover_complete (typed : Typed p w) (route : Reach w z) (done_ : finished z = true)
    (enough : remaining w ≤ fuel) : ∃ order, discover w fuel = some order := by
  induction fuel generalizing w with
  | zero =>
    cases hw : finished w with
    | true => exact ⟨[], by simp [discover,hw]⟩
    | false =>
      obtain ⟨_,move⟩ := unfinished_moves route done_ hw
      have dec := step_consumes_one move
      omega
  | succ n ih =>
    cases hw : finished w with
    | true => exact ⟨[], by simp [discover,hw]⟩
    | false =>
      obtain ⟨_,live⟩ := unfinished_moves route done_ hw
      obtain ⟨i,v,pick⟩ := choice_exists live
      have st := fire_iff.mp ⟨i, choice pick⟩
      have future := route_survives typed done_ route (.cons st (.nil _))
      have dec := step_consumes_one st
      obtain ⟨es,rest⟩ := ih (preserved typed st) future (by omega)
      exact ⟨i :: es, by simp [discover,hw,pick,rest]⟩

theorem infer_sound {p : Network t c} (h : infer p = some order) : certificate p order = true := by
  cases ht : typed p with
  | false => simp [infer,ht] at h
  | true =>
    have pass : discover (start p) (remaining (start p)) = some order := by simpa [infer,ht] using h
    obtain ⟨_, ran, done_⟩ := discover_sound pass
    simp [certificate,ht,ran,done_]

/-- For this subclass automatic inference finds a certificate exactly when
    any complete order can be certified, regardless of dispatch order. -/
theorem infer_exact (p : Network t c) : (∃ order, infer p = some order) ↔ ∃ order, certificate p order = true := by
  constructor
  · rintro ⟨order,h⟩; exact ⟨order, infer_sound h⟩
  · rintro ⟨order,ok⟩
    obtain ⟨z, _, done_, future⟩ := certificate_complete p order ok
    have ht := (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨es,h⟩ := discover_complete (typed_start p ht) (future _ (.nil _)) done_ (Nat.le_refl _)
    exact ⟨es, by simpa [infer,ht] using h⟩

theorem Reach.snoc (h : Reach w v) (st : Step v z) : Reach w z := by
  induction h with
  | nil => exact .cons st (.nil _)
  | cons head _ ih => exact .cons head (ih st)

/-- Unsuccessful scheduler turns can stutter. Weak fairness serves any task
    whose next operation stays enabled at every turn from some time onward. -/
def Scheduled (run : Nat → World t c) := ∀ n, run (n+1) = run n ∨ Step (run n) (run (n+1))

def WeakFair (run : Nat → World t c) := ∀ i n,
  (∀ m, n ≤ m → (fire (run m) i).isSome) → ∃ m, n ≤ m ∧ fire (run m) i = some (run (m+1))

private theorem scheduled_reach (sched : Scheduled run) (n : Nat) : Reach (run 0) (run n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => rcases sched n with idle | step; exact idle ▸ ih; exact ih.snoc step

private theorem eventual_step (sched : Scheduled run) (fair : WeakFair run)
    (live : ∃ v, Step (run n) v) : ∃ m, n ≤ m ∧ Step (run m) (run (m+1)) := by
  apply Classical.byContradiction
  intro denied
  have allIdle (m : Nat) (hm : n ≤ m) (step : Step (run m) (run (m+1))) := denied ⟨m,hm,step⟩
  have constant : ∀ k, run (n + k) = run n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      cases sched (n+k) with
      | inl idle => exact idle.trans ih
      | inr step => exact False.elim (allIdle (n+k) (by omega) step)
  obtain ⟨_, move⟩ := live
  obtain ⟨i, did⟩ := fire_iff.mpr move
  obtain ⟨m, after, ran⟩ := fair i n (fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp [constant k, did])
  exact allIdle m after (fire_iff.mp ⟨i, ran⟩)

private theorem eventually_done (p : Network t c) (ok : certificate p order = true)
    {run : Nat → World t c} (initial : run 0 = start p) (sched : Scheduled run)
    (service : ∀ n, (∃ v, Step (run n) v) → ∃ m, n ≤ m ∧ Step (run m) (run (m+1))) :
    ∃ n, finished (run n) = true := by
  have monotone (n k : Nat) : remaining (run (n+k)) ≤ remaining (run n) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      change remaining (run (n+k+1)) ≤ _
      rcases sched (n+k) with idle | move
      · rwa [idle]
      · have dec := step_consumes_one move
        omega
  have finishFrom (v : Nat) : ∀ n, remaining (run n) = v → ∃ m, finished (run m) = true := by
    induction v using Nat.strongRecOn with
    | ind v earlier =>
      intro n count
      cases done_ : finished (run n) with
      | true => exact ⟨n,done_⟩
      | false =>
        have reached : Reach (start p) (run n) := initial ▸ scheduled_reach sched n
        obtain ⟨m, hm, move⟩ := service n (global_progress p order ok reached done_)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        have before := monotone n k
        have dec := step_consumes_one move
        exact earlier _ (by omega) (n+k+1) rfl
  exact finishFrom _ 0 rfl

theorem fair_completion (p : Network t c) (ok : certificate p order = true) {run : Nat → World t c}
    (initial : run 0 = start p) (sched : Scheduled run) (fair : WeakFair run) :
    ∃ n, finished (run n) = true :=
  eventually_done p ok initial sched (fun _ live => eventual_step sched fair live)

theorem work_conserving_completion (p : Network t c) (ok : certificate p order = true) {run : Nat → World t c}
    (initial : run 0 = start p) (sched : Scheduled run)
    (work : ∀ n, (∃ v, Step (run n) v) → Step (run n) (run (n+1))) :
    ∃ n, finished (run n) = true :=
  eventually_done p ok initial sched (fun n live => ⟨n, Nat.le_refl _, work n live⟩)

namespace Example

private def request : List (Cmd 2) := [.send 0 (.word 11), .send 0 (.word 12), .recv 1 .bit, .recv 1 .bit]

private def network (server : List (Cmd 2)) : Network 2 2 :=
  ⟨id, (fun ch => if ch = 0 then 1 else 0), (fun ch => if ch = 0 then .word else .bit),
    (fun i => if i = 0 then request else server)⟩

def pipeline := network [.recv 0 .word, .send 1 (.bit true), .recv 0 .word, .send 1 (.bit false)]

def order : List (Fin 2) := [0, 1, 0, 1, 1, 0, 1, 0]

theorem accepted : certificate pipeline order = true := by decide

theorem inferred_pipeline : infer pipeline = some [0,1,0,1,0,1,1,0] := by decide

theorem delivered : (replay (start pipeline) order).map (fun w => ((w.fifo 0).received, (w.fifo 1).received)) =
    some ([.word 11, .word 12], [.bit true, .bit false]) := by decide

theorem idle_forever : Scheduled (fun _ => start pipeline) ∧ finished (start pipeline) = false ∧
    ¬WeakFair (fun _ => start pipeline) := by
  refine ⟨fun _ => .inl rfl, by decide, ?_⟩
  intro fair
  have ready : (fire (start pipeline) 0).isSome := by decide
  obtain ⟨_, _, ran⟩ := fair 0 0 (fun _ _ => ready)
  have loop : Step (start pipeline) (start pipeline) := fire_iff.mp ⟨0, ran⟩
  have dec := step_consumes_one loop
  omega

def cycle := network [.send 1 (.bit true), .send 1 (.bit false), .recv 0 .word, .recv 0 .word]

private def project (ch : Fin c) : List (Cmd c) → Protocol.Proc
  | [] => .stop
  | .send k v :: tail => if k = ch then .send v (project ch tail) else project ch tail
  | .recv k want :: tail => if k = ch then .recv want (project ch tail) else project ch tail

/-- The project's independent protocol checker accepts both sides of each
    channel as a pair of dual sessions. Only their interleaving is wrong. -/
theorem dual_endpoints : typed cycle = true ∧ ∀ ch,
    let k := cycle.payload ch
    let proto := Protocol.Session.send k (.send k .done)
    Protocol.check (project ch (cycle.script (cycle.tx ch))) proto = true ∧
    Protocol.check (project ch (cycle.script (cycle.rx ch))) (Protocol.dual proto) = true := by decide

def blocked := (replay (start cycle) [0,1]).getD (start cycle)

theorem full_queues : (blocked.fifo 0).pending = [.word 11] ∧ (blocked.fifo 1).pending = [.bit true] := by decide

/-- Both tasks made a successful send. Each now needs a slot in its full
    outgoing queue before it can service its incoming one. -/
theorem cyclic_deadlock : Reach (start cycle) blocked ∧ finished blocked = false ∧ ¬∃ v, Step blocked v := by
  refine ⟨replay_reaches _ (show replay (start cycle) [0,1] = some blocked from rfl), by decide, ?_⟩
  have paused : ∀ i, (fire blocked i).isNone := by decide
  rintro ⟨v,move⟩
  obtain ⟨i,raw⟩ := fire_iff.mpr move
  simpa [raw] using paused i

theorem cycle_rejected (order : List (Fin 2)) : certificate cycle order = false := by
  cases ok : certificate cycle order with
  | false => rfl
  | true => exact False.elim (cyclic_deadlock.2.2 (global_progress cycle order ok cyclic_deadlock.1 cyclic_deadlock.2.1))

theorem inferred_cycle : infer cycle = none := by decide

end Example

end Vive.Deadlock
