import Colang.Io
import Colang.Arena

/-!
A finite table for single-shot asynchronous reads. Each installed operation owns a pair
of wire tags. Submitting one cancellation adds a second outstanding completion. Buffer
disposal and retirement of the operation's identity can therefore occur at different times.
-/

namespace Colang.Reactor

open Colang.Memory (Span)
open Colang.Arena (Key)

private def ordinal (k : Key n top) := (top + 1) * k.slot.val + k.gen.val

def tags (k : Key n top) : Io.Tags := ⟨2 * ordinal k, 2 * ordinal k + 1, by omega⟩

/-- Invert the packed (slot, generation, kind) tag. The low bit belongs to the
    single-operation decoder. This lookup takes no scan of the other slots. -/
def unpack (n top tag : Nat) : Option (Key n top) :=
  let entry := tag / 2
  let i := entry / (top + 1)
  if h : i < n then some ⟨⟨i, h⟩, ⟨entry % (top + 1), Nat.mod_lt _ (by omega)⟩⟩
  else none

private theorem unpack_word (k : Key n top) {tag : Nat} (word : tag / 2 = ordinal k) :
    unpack n top tag = some k := by
  cases k with
  | mk i g =>
    simp [unpack, word, ordinal, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt g.isLt,
      Nat.mod_eq_of_lt g.isLt, i.isLt]

@[simp] theorem unpack_target (k : Key n top) : unpack n top (tags k).target = some k :=
  unpack_word k (by simp [tags])

@[simp] theorem unpack_cancel (k : Key n top) : unpack n top (tags k).cancel = some k :=
  unpack_word k (by simp [tags, Nat.mul_add_div (by decide : 0 < 2)])

/-- Checks at table creation ensure the whole tag namespace fits the 64-bit wire format. -/
def FitsWire (slots top : Nat) := 2 * ((top + 1) * slots) ≤ 2 ^ 64

theorem fits_wire (pool : FitsWire n top) (k : Key n top) : (tags k).cancel < 2 ^ 64 := by
  have within := Nat.mul_le_mul_left (top + 1) (Nat.succ_le_of_lt k.slot.isLt)
  rw [Nat.mul_succ] at within
  have g := k.gen.isLt
  unfold FitsWire at pool
  simp only [tags, ordinal]
  omega

inductive Waiting where
  | target
  | both
  | targetAfterAck
  | ackAfterTarget
  deriving DecidableEq, Repr

def Waiting.phase : Waiting → Io.Phase
  | .target => .pending false
  | .both | .targetAfterAck => .pending true
  | .ackAfterTarget => .released

inductive Effect where
  | acknowledged
  | returned (result : Io.Result)
  | reaped (result : Io.Result)
  deriving DecidableEq, Repr

structure Delivery where
  remaining : Option Waiting
  effect : Effect
  deriving DecidableEq, Repr

def handle : Waiting → Io.Packet → Option Delivery
  | .target, .target r => some ⟨none, .returned r⟩
  | .both, .target r => some ⟨some .ackAfterTarget, .reaped r⟩
  | .targetAfterAck, .target r => some ⟨none, .reaped r⟩
  | .both, .cancelAck => some ⟨some .targetAfterAck, .acknowledged⟩
  | .ackAfterTarget, .cancelAck => some ⟨none, .acknowledged⟩
  | _, _ => none

structure Table (n top : Nat) where
  registry : Arena.Table n top Span
  waiting : Fin n → Waiting
  wireBound : FitsWire n top

def empty? (n top : Nat) : Option (Table n top) :=
  if h : 2 * ((top + 1) * n) ≤ 2 ^ 64 then
    some ⟨fun _ => .vacant 0, fun _ => .target, h⟩
  else none

/-- A modification either installs/removes an arena entry or only updates its waiting state.
    The immutable allocation span and key survive cancellation. -/
private structure Change (n top : Nat) where
  atSlot : Fin n
  entry : Option (Arena.Op top Span)
  waiting : Waiting

private def applyChange (t : Table n top) (c : Change n top) : Table n top :=
  { t with
    registry := match c.entry with
      | none => t.registry
      | some op => Arena.step .retire t.registry (c.atSlot, op)
    waiting := fun i => if i = c.atSlot then c.waiting else t.waiting i }

def admit? (t : Table n top) (i : Fin n) (s : Span) : Option (Key n top × Table n top) :=
  match t.registry i with
  | .vacant gen => some (⟨i, gen⟩, applyChange t ⟨i, some (.insert s), .target⟩)
  | _ => none

def cancel? (t : Table n top) (k : Key n top) : Option (Table n top) := do
  let _ ← Arena.lookup t.registry k
  if t.waiting k.slot = .target then return applyChange t ⟨k.slot, none, .both⟩
  else none

structure Route (n top : Nat) where
  key : Key n top
  span : Span
  packet : Io.Packet
  delivery : Delivery

/-- A completion must name a live generation, decode for its span, and correspond
    to an outstanding target or cancellation submission. Duplicates leave the table alone. -/
def route? (t : Table n top) (w : Io.Wire) : Option (Route n top) := do
  let key ← unpack n top w.tag
  let span ← Arena.lookup t.registry key
  let packet ← Io.decode (tags key) span w
  let delivery ← handle (t.waiting key.slot) packet
  return ⟨key, span, packet, delivery⟩

private def commit (t : Table n top) (r : Route n top) : Table n top :=
  match r.delivery.remaining with
  | some owner => applyChange t ⟨r.key.slot, none, owner⟩
  | none => applyChange t ⟨r.key.slot, some (.erase r.key.gen), .target⟩

def deliver? (t : Table n top) (w : Io.Wire) : Option (Effect × Table n top) := do
  let r ← route? t w
  return (r.delivery.effect, commit t r)

theorem admitted {t next : Table n top} {k : Key n top} {i : Fin n} {s : Span}
    (ok : admit? t i s = some (k, next)) :
    k.slot = i ∧ Arena.lookup next.registry k = some s ∧ next.waiting k.slot = .target := by
  cases h : t.registry i <;> simp [admit?, h] at ok
  obtain ⟨rfl, rfl⟩ := ok
  simp [applyChange, Arena.lookup, Arena.step, h]

/-- A successful cancel publication marks both receipts outstanding and gives the
    buffer driver its abandonment transition. The target tag keeps its slot. -/
theorem cancel_starts_wait {t next : Table n top} {k : Key n top} (ok : cancel? t k = some next) :
    ∃ s, Arena.lookup next.registry k = some s ∧ next.waiting k.slot = .both ∧
    Nonempty (Io.Step s (t.waiting k.slot).phase (next.waiting k.slot).phase) := by
  cases live : Arena.lookup t.registry k <;> simp [cancel?, live] at ok
  obtain ⟨start, rfl⟩ := ok
  exact ⟨_, live, by simp [applyChange], ⟨by simpa [applyChange, start, Waiting.phase] using
    (Io.Step.abandon (span := _))⟩⟩

theorem route_facts {t : Table n top} {w : Io.Wire} {r : Route n top} (h : route? t w = some r) :
    unpack n top w.tag = some r.key ∧ Arena.lookup t.registry r.key = some r.span ∧
    Io.decode (tags r.key) r.span w = some r.packet ∧
    handle (t.waiting r.key.slot) r.packet = some r.delivery := by
  unfold route? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some] at h
  obtain ⟨k, hk, s, hs, p, hp, d, hd, e⟩ := h
  cases e
  exact ⟨hk, hs, hp, hd⟩

/-- If any target/cancel packet for k is delivered, its destination must be k.
    This includes the target of one live operation versus the cancel tag of another. -/
theorem no_misrouting {t : Table n top} {w : Io.Wire} {r : Route n top} (k : Key n top)
    (sent : w.tag = (tags k).target ∨ w.tag = (tags k).cancel) (routed : route? t w = some r) :
    r.key = k := by
  have hk := (route_facts routed).1
  rcases sent with h | h <;> simp [h] at hk <;> exact hk.symm

inductive Kind where
  | target | cancel
  deriving DecidableEq

def wants : Option Waiting → Kind → Bool
  | some .both, _ => true
  | some .ackAfterTarget, .cancel => true
  | some .target, .target | some .targetAfterAck, .target => true
  | _, _ => false

def kind : Io.Packet → Kind
  | .cancelAck => .cancel
  | .target _ => .target

/-- Delivery consumes exactly the obligation for the packet received. -/
theorem consume_exactly_one {before : Waiting} {p : Io.Packet} {d : Delivery}
    (handled : handle before p = some d) (k : Kind) :
    wants (some before) (kind p) = true ∧
    wants d.remaining k = (wants (some before) k && decide (k ≠ kind p)) := by
  cases before <;> cases p <;> cases k <;>
    simp [handle] at handled <;> cases handled <;> exact ⟨rfl, rfl⟩

inductive Event (n top : Nat) where
  | admit (i : Fin n) (s : Span)
  | cancel (k : Key n top)
  | completion (wire : Io.Wire)

def step (t : Table n top) : Event n top → Table n top
  | .admit i s => ((admit? t i s).map Prod.snd).getD t
  | .cancel k => (cancel? t k).getD t
  | .completion w => ((deliver? t w).map Prod.snd).getD t

def run (t : Table n top) (events : List (Event n top)) : Table n top :=
  events.foldl step t

private theorem registry_step (t : Table n top) (e : Event n top) :
    ∃ ops, (step t e).registry = Arena.run .retire t.registry ops := by
  cases e with
  | admit i s =>
    cases h : t.registry i with
    | vacant gen => exact ⟨[(i, .insert s)], by simp [step, admit?, h, applyChange, Arena.run]⟩
    | live gen s | retired => exact ⟨[], by simp [step, admit?, h, Arena.run]⟩
  | cancel key =>
    refine ⟨[], ?_⟩
    cases h : Arena.lookup t.registry key <;> cases wait : t.waiting key.slot <;>
      simp [step, cancel?, h, wait, applyChange, Arena.run]
  | completion wire =>
    cases h : route? t wire with
    | none => exact ⟨[], by simp [step, deliver?, h, Arena.run]⟩
    | some r =>
      cases more : r.delivery.remaining with
      | none => exact ⟨[(r.key.slot, .erase r.key.gen)], by
          simp [step, deliver?, h, commit, more, applyChange, Arena.run]⟩
      | some _ => exact ⟨[], by simp [step, deliver?, h, commit, more, applyChange, Arena.run]⟩

private theorem registry_history (t : Table n top) (events : List (Event n top)) :
    ∃ ops, (run t events).registry = Arena.run .retire t.registry ops := by
  induction events generalizing t with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
    obtain ⟨head, eh⟩ := registry_step t e
    obtain ⟨tail, et⟩ := ih (step t e)
    rw [eh] at et
    exact ⟨head ++ tail, by simpa [run, Arena.run, List.foldl_append] using et⟩

/-- After the last required completion removes an operation, neither tag can ever be
    routed again on this table lineage. This includes duplicates after slot reuse.
    Generation exhaustion retires a slot. No limits on the later event sequence. -/
theorem retired_tag_stays_invalid {t after : Table n top} {first old : Io.Wire}
    {r : Route n top} {effect : Effect}
    (routed : route? t first = some r) (done : r.delivery.remaining = none)
    (advanced : deliver? t first = some (effect, after))
    (tag : old.tag = (tags r.key).target ∨ old.tag = (tags r.key).cancel)
    (events : List (Event n top)) :
    route? (run after events) old = none := by
  have present := (route_facts routed).2.1
  have erased : after.registry = Arena.step .retire t.registry (r.key.slot, .erase r.key.gen) := by
    simp [deliver?, routed] at advanced
    rw [← advanced.2]
    simp [commit, done, applyChange]
  obtain ⟨later, laterEq⟩ := registry_history after events
  have gone := Arena.erased_key_stays_invalid present later
  rw [← erased, ← laterEq] at gone
  rcases tag with h | h <;> simp [route?, h, gone]

theorem more_receipts_keep_slot {t after : Table n top} {w : Io.Wire}
    {r : Route n top} {e : Effect} {wait : Waiting}
    (routed : route? t w = some r) (more : r.delivery.remaining = some wait)
    (advanced : deliver? t w = some (e, after)) (newSpan : Span) :
    Arena.lookup after.registry r.key = some r.span ∧ after.waiting r.key.slot = wait ∧
    admit? after r.key.slot newSpan = none := by
  have current := (route_facts routed).2.1
  simp [deliver?, routed] at advanced
  rw [← advanced.2]
  simp only [commit, more, applyChange, ↓reduceIte, current, true_and]
  cases stock : t.registry r.key.slot <;> simp_all [admit?, applyChange, Arena.lookup]

private theorem decoded_count {ts : Io.Tags} {s : Span} {w : Io.Wire} {r : Io.Result}
    (h : Io.decode ts s w = some (.target r)) : r.initialized ≤ s.len := by
  unfold Io.decode at h
  split at h <;> split at h <;> simp_all

/-- Run the original single-shot raw machine on the device's actual writes, followed
    by the target receipt. Its checks are independent of the multi-operation table. -/
def targetRun (ts : Io.Tags) (s : Span) (m : Io.Raw) (x : Io.Transfer) (keep : Bool) :
    Except Io.Fault Io.Raw := do
  let completed ← Io.execute ts s m (.dma x)
  Io.execute ts s completed (.consume x.result keep)

private theorem perform_target {ts : Io.Tags} {s : Span} {m : Io.Raw} (abandoned : Bool)
    (x : Io.Transfer) (bound : x.bytes.length ≤ s.len) (h : Io.Models ts s (.pending abandoned) m) :
    ∃ next, targetRun ts s m x (!abandoned) = .ok next ∧
    Io.Models ts s (if abandoned then .released else .returned x.result) next := by
  obtain ⟨middle, done, mid⟩ := Io.step_sound (.deviceDone abandoned x bound) h
  change Io.execute ts s m (.dma x) = .ok middle at done
  cases abandoned with
  | false =>
    obtain ⟨next, delivered, ok⟩ := Io.step_sound (.receive x.result) mid
    exact ⟨next, by simpa [targetRun, done, Io.Step.erase] using delivered, ok⟩
  | true =>
    obtain ⟨next, delivered, ok⟩ := Io.step_sound (.reap x.result) mid
    exact ⟨next, by simpa [targetRun, done, Io.Step.erase] using delivered, ok⟩

/-- A routed target returns the buffer to its caller or reaps an abandoned buffer.
    The driver must attribute the writes to this operation and report their actual count.
    The decoder proves the bound on that count. These hypotheses exclude forged receipts. -/
theorem target_refines {t : Table n top} {w : Io.Wire} {r : Route n top} {m : Io.Raw}
    (routed : route? t w = some r) (x : Io.Transfer) (actual : r.packet = .target x.result)
    (valid : Io.Models (tags r.key) r.span (t.waiting r.key.slot).phase m) :
    ∃ keep next, r.delivery.effect = (if keep then .returned x.result else .reaped x.result) ∧
    targetRun (tags r.key) r.span m x keep = .ok next ∧
    Io.Models (tags r.key) r.span (if keep then .returned x.result else .released) next := by
  obtain ⟨_, _, wire, taken⟩ := route_facts routed
  rw [actual] at wire taken
  have bound : x.bytes.length ≤ r.span.len := by simpa using decoded_count wire
  cases state : t.waiting r.key.slot <;> simp [state, handle] at taken
  · obtain ⟨next, ran, ok⟩ := perform_target false x bound (by simpa [state, Waiting.phase] using valid)
    exact ⟨true, next, by simp [← taken], ran, ok⟩
  · obtain ⟨next, ran, ok⟩ := perform_target true x bound (by simpa [state, Waiting.phase] using valid)
    exact ⟨false, next, by simp [← taken], ran, ok⟩
  · obtain ⟨next, ran, ok⟩ := perform_target true x bound (by simpa [state, Waiting.phase] using valid)
    exact ⟨false, next, by simp [← taken], ran, ok⟩

theorem cancel_ack_no_buffer_effect {t : Table n top} {w : Io.Wire} {r : Route n top}
    (routed : route? t w = some r) (ack : r.packet = .cancelAck) (m : Io.Raw) :
    r.delivery.effect = .acknowledged ∧ Io.execute (tags r.key) r.span m (.acknowledge w) = .ok m := by
  obtain ⟨_, _, wire, handled⟩ := route_facts routed
  rw [ack] at wire handled
  cases state : t.waiting r.key.slot <;> simp [handle, state] at handled <;>
    simp [← handled, Io.execute, wire]

namespace Example

private def buf : Span := ⟨0, 0, 4⟩

-- Two independent single-read decoders can interpret the same wire tag differently.
example : Io.decode ⟨10, 20, by decide⟩ buf ⟨20, .read 0⟩ = some .cancelAck ∧
    Io.decode ⟨20, 30, by decide⟩ buf ⟨20, .read 0⟩ = some (.target (.read 0)) := by decide

private def reuse : Option (List Effect × List Bool) := do
  let t ← empty? 2 1
  let (a, t) ← admit? t 0 buf
  let (b, t) ← admit? t 1 ⟨1, 0, 3⟩
  let t ← cancel? t a
  let (reapedA, t) ← deliver? t ⟨(tags a).target, .read 4⟩
  let reserved := (admit? t 0 buf).isNone
  let duplicateTarget := (route? t ⟨(tags a).target, .read 4⟩).isNone
  let ackA : Io.Wire := ⟨(tags a).cancel, .read 0⟩
  let (ack, t) ← deliver? t ackA
  let (c, t) ← admit? t 0 buf
  let duplicateAfterReuse := (route? t ackA).isNone
  let unsubmittedCancel := (route? t ⟨(tags c).cancel, .read 0⟩).isNone
  let (returnedC, t) ← deliver? t ⟨(tags c).target, .read 2⟩
  let exhausted := (admit? t 0 buf).isNone
  let (returnedB, _) ← deliver? t ⟨(tags b).target, .read 1⟩
  return ([reapedA, ack, returnedC, returnedB],
    [reserved, duplicateTarget, duplicateAfterReuse, unsubmittedCancel, exhausted])

example : reuse = some ([.reaped (.read 4), .acknowledged, .returned (.read 2), .returned (.read 1)],
    [true, true, true, true, true]) := by decide

private def ackFirst : Option (Bool × Effect × Effect) := do
  let t ← empty? 1 1
  let (k, t) ← admit? t 0 buf
  let t ← cancel? t k
  let wire : Io.Wire := ⟨(tags k).cancel, .error 2⟩
  let (ack, t) ← deliver? t wire
  let waiting := (admit? t 0 buf).isNone && (route? t wire).isNone
  let (outcome, t) ← deliver? t ⟨(tags k).target, .error 125⟩
  let _ ← admit? t 0 buf
  return (waiting, ack, outcome)

example : ackFirst = some (true, .acknowledged, .reaped (.error 125)) := by decide

end Example

end Colang.Reactor
