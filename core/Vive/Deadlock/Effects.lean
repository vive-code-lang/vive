import Vive.Deadlock

namespace Vive.Deadlock

open Protocol (Kind Value)

/-- A frontend can describe a communication step without constructing a payload. -/
inductive Action (channels : Nat) where
  | send (channel : Fin channels) (kind : Kind)
  | recv (channel : Fin channels) (kind : Kind)
  deriving DecidableEq, Repr

/-- Each channel has a designated producer, consumer and message kind.
    Each worker supplies its ordered communication actions. -/
structure Effects (tasks channels : Nat) where
  tx : Fin channels → Fin tasks
  rx : Fin channels → Fin tasks
  payload : Fin channels → Kind
  script : Fin tasks → List (Action channels)

private def representative : Kind → Value
  | .word => .word 0
  | .bit => .bit false

private def sample (v : Value) := representative v.kind

@[simp] private theorem sample_kind (v : Value) : (sample v).kind = v.kind := by cases v <;> rfl

def Cmd.action : Cmd c → Action c
  | .send ch v => .send ch v.kind
  | .recv ch k => .recv ch k

private def Action.model : Action c → Cmd c
  | .send ch k => .send ch (representative k)
  | .recv ch k => .recv ch k

private def command (a : Cmd c) := a.action.model

def Network.effects (p : Network t c) : Effects t c :=
  ⟨p.tx, p.rx, p.payload, fun i => (p.script i).map Cmd.action⟩

private def Effects.network (e : Effects t c) : Network t c :=
  ⟨e.tx, e.rx, e.payload, fun i => (e.script i).map Action.model⟩

/-- Check a supplied interleaving against this communication signature. -/
def Effects.certifies (e : Effects t c) (order : List (Fin t)) := certificate e.network order

/-- Find a completion schedule using only channel identities, ownership,
    operation order and payload types. -/
def Effects.infer (e : Effects t c) := Deadlock.infer e.network

private theorem script (p : Network t c) (i : Fin t) :
    p.effects.network.script i = (p.script i).map command := by
  simp [Network.effects, Effects.network, List.map_map, command, Function.comp_def]

private def queue (q : Channel.Queue) : Channel.Queue :=
  {q with pending := q.pending.map sample, sent := q.sent.map sample,
          received := q.received.map sample, discarded := q.discarded.map sample}

private def world (w : World t c) : World t c :=
  ⟨fun i => (w.todo i).map command, fun ch => queue (w.fifo ch)⟩

private theorem started (p : Network t c) : start p.effects.network = world (start p) := by
  unfold start world
  congr 1
  exact funext (script p)

private theorem send_step (ch : Fin c) (v : Value) (q : Channel.Queue) :
    perform (.send ch v) q =
      if q.ends.tx && q.ends.rx && q.pending.isEmpty then some (q.push v) else none := by
  rcases q with ⟨⟨tx, rx⟩, pending, sent, received, discarded⟩
  cases tx <;> cases rx <;> cases pending <;> rfl

private theorem receive_step (ch : Fin c) (k : Kind) (q : Channel.Queue) :
    perform (.recv ch k) q = match q.pending with
      | [] => none
      | v :: tail => if q.ends.rx && (v.kind == k) then some (q.pop v tail) else none := by
  rcases q with ⟨⟨tx, rx⟩, pending, sent, received, discarded⟩
  cases tx <;> cases rx <;> cases pending with
  | nil => rfl
  | cons v tail => cases v <;> cases k <;> rfl

@[simp] private theorem map_empty (f : α → β) (xs : List α) : (xs.map f).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

private theorem performed (a : Cmd c) (q : Channel.Queue) :
    perform (command a) (queue q) = (perform a q).map queue := by
  cases a with
  | send ch v =>
    simp only [command, Cmd.action, Action.model, send_step, queue, map_empty]
    split <;> simp [Channel.Queue.push, queue, sample]
  | recv ch k =>
    rcases q with ⟨ends, pending, sent, received, discarded⟩
    cases pending with
    | nil => simp [command, Cmd.action, Action.model, queue, receive_step]
    | cons v tail =>
      simp only [command, Cmd.action, Action.model, queue, receive_step, List.map_cons, sample_kind]
      split <;> simp [queue, Channel.Queue.pop]

private theorem advanced (w : World t c) (i : Fin t) (ch : Fin c) (tail : List (Cmd c)) (q : Channel.Queue) :
    world (advance w i ch tail q) = advance (world w) i ch (tail.map command) (queue q) := by
  cases w with | mk todo fifo =>
    unfold world advance
    rw [World.mk.injEq]
    constructor
    · funext j
      change (if j = i then tail else todo j).map command =
        (if j = i then tail.map command else (todo j).map command)
      split <;> rfl
    · funext j
      change queue (if j = ch then q else fifo j) =
        (if j = ch then queue q else queue (fifo j))
      split <;> rfl

private theorem fired (w : World t c) (i : Fin t) :
    fire (world w) i = (fire w i).map world := by
  cases hw : w.todo i with
  | nil => simp [fire, world, hw]
  | cons a tail =>
    have channel : (command a).channel = a.channel := by cases a <;> rfl
    simp only [fire, world, hw, List.map_cons, channel]
    rw [performed]
    cases step : perform a (w.fifo a.channel) with
    | none => rfl
    | some q => exact congrArg some (advanced w i a.channel tail q).symm

private theorem replayed (w : World t c) (order : List (Fin t)) :
    replay (world w) order = (replay w order).map world := by
  induction order generalizing w with
  | nil => rfl
  | cons i rest ih =>
    simp only [replay, fired]
    cases ran : fire w i with
    | none => rfl
    | some next => exact ih next

private theorem owns_command (p : Network t c) (i : Fin t) (a : Cmd c) :
    owns p.effects.network i (command a) = owns p i a := by
  cases a with
  | send ch v => cases v <;> rfl
  | recv ch k => rfl

private theorem typed_effects (p : Network t c) : typed p.effects.network = typed p := by
  unfold typed
  have projects : (fun i => (p.effects.network.script i).all (owns p.effects.network i)) =
      (fun i => (p.script i).all (owns p i)) := by
    funext i
    rw [script, List.all_map]
    exact congrArg (p.script i).all (funext (owns_command p i))
  rw [projects]

private theorem done_effects (w : World t c) : finished (world w) = finished w := by
  rw [Bool.eq_iff_iff]
  simp [finished, world, queue, List.all_eq_true, List.mem_ofFn]

/-- The same schedule certifies the concrete network and its typed communication effects. -/
theorem certificate_effects (p : Network t c) (order : List (Fin t)) :
    p.effects.certifies order = certificate p order := by
  unfold Effects.certifies
  rw [certificate, certificate, typed_effects, started, replayed]
  cases replay (start p) order with
  | none => rfl
  | some w => simp [done_effects]

/-- Infer on types once. Any actual payloads with these same ordered effects
    inherit the checked certificate and its progress and completion theorems. -/
theorem certificate_of_effects {p : Network t c} {effects : Effects t c} {order : List (Fin t)}
    (same : p.effects = effects) (checked : effects.infer = some order) :
    certificate p order = true := by
  rw [← certificate_effects, same]
  exact infer_sound checked

/-- In this finite, deterministic SPSC model, discarding payload values
    neither admits a previously rejected network nor rejects an admitted one. -/
theorem infer_effects_iff (p : Network t c) :
    (∃ order, p.effects.infer = some order) ↔ ∃ order, infer p = some order := by
  unfold Effects.infer
  rw [infer_exact, infer_exact]
  change (∃ order, p.effects.certifies order = true) ↔ _
  simp only [certificate_effects]

end Vive.Deadlock
