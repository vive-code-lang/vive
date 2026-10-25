import Colang.Language
import Colang.Protocol

/-!
A bounded FIFO shared by siblings in the common Language machine. All accesses
to the FIFO are one atomic channel operation. The two ends can move to separate
tasks. The sends, receives and discards in the queue are observations used in
the proof; the runtime needs just the open ends and pending data.
-/
namespace Colang.Channel

open Protocol (Kind Value)
open Language (Effect)

inductive Side where | tx | rx
  deriving Repr, DecidableEq

structure Rights where
  tx : Bool := false
  rx : Bool := false
  deriving Repr, DecidableEq

namespace Rights

def both : Rights := ⟨true, true⟩
def sender : Rights := ⟨true, false⟩
def receiver : Rights := ⟨false, true⟩

def has (t : Rights) : Side → Bool | .tx => t.tx | .rx => t.rx
def left (t mask : Rights) : Rights := ⟨t.tx && mask.tx, t.rx && mask.rx⟩
def right (t mask : Rights) : Rights := ⟨t.tx && !mask.tx, t.rx && !mask.rx⟩
def union (l r : Rights) : Rights := ⟨l.tx || r.tx, l.rx || r.rx⟩
def drop (t : Rights) : Side → Rights
  | .tx => {t with tx := false}
  | .rx => {t with rx := false}

@[simp] theorem has_left (t mask : Rights) (s : Side) :
    (t.left mask).has s = (t.has s && mask.has s) := by cases s <;> rfl
@[simp] theorem has_right (t mask : Rights) (s : Side) :
    (t.right mask).has s = (t.has s && !mask.has s) := by cases s <;> rfl
@[simp] theorem has_union (l r : Rights) (s : Side) :
    (l.union r).has s = (l.has s || r.has s) := by cases s <;> rfl
@[simp] theorem has_drop (t : Rights) (s j : Side) :
    (t.drop s).has j = if s = j then false else t.has j := by cases s <;> cases j <;> rfl

end Rights

structure Queue where
  ends : Rights := .both
  pending : List Value := []
  sent : List Value := []
  received : List Value := []
  discarded : List Value := []
  deriving Repr, DecidableEq

def Queue.push (g : Queue) (v : Value) : Queue :=
  {g with pending := g.pending ++ [v], sent := g.sent ++ [v]}

def Queue.pop (g : Queue) (v : Value) (tail : List Value) : Queue :=
  {g with pending := tail, received := g.received ++ [v]}

def Queue.close (g : Queue) : Side → Queue
  | .tx => {g with ends := g.ends.drop .tx}
  | .rx => {g with ends := g.ends.drop .rx, pending := [], discarded := g.pending ++ g.discarded}

structure Valid (kind : Kind) (capacity : Nat) (q : Queue) : Prop where
  bounded : q.pending.length ≤ capacity
  typed : ∀ v ∈ q.sent, v.kind = kind
  ordered : q.sent = q.received ++ q.pending ++ q.discarded
  noDiscard : q.ends.rx = true → q.discarded = []
  drained : q.ends.rx = false → q.pending = []

theorem initial_valid (k : Kind) (n : Nat) : Valid k n {} := by
  constructor <;> simp [Rights.both]

private theorem push_valid (h : Valid k n g) (openRx : g.ends.rx = true)
    (room : g.pending.length < n) (ty : v.kind = k) : Valid k n (g.push v) := by
  have nd := h.noDiscard openRx
  refine ⟨by simpa [Queue.push] using room, ?_, ?_, fun _ => nd, ?_⟩
  · intro w mem
    rcases List.mem_append.mp mem with old | new
    · exact h.typed w old
    · simp at new
      simpa [new] using ty
  · simp [Queue.push, h.ordered, nd, List.append_assoc]
  · simp [Queue.push, openRx]

private theorem pop_valid (h : Valid k n g) (front : g.pending = v :: tail) :
    Valid k n (g.pop v tail) ∧ v.kind = k := by
  have room := h.bounded
  rw [front] at room
  refine ⟨⟨by simp [Queue.pop]; simp only [List.length_cons] at room; omega,
    h.typed, ?_, h.noDiscard, ?_⟩, ?_⟩
  · simp [Queue.pop, h.ordered, front, List.append_assoc]
  · intro closed
    have empty := h.drained closed
    simp [front] at empty
  · apply h.typed
    simp [h.ordered, front]

theorem close_valid (h : Valid k n g) (s : Side) : Valid k n (g.close s) := by
  cases s with
  | tx => exact ⟨h.bounded, h.typed, h.ordered, h.noDiscard, h.drained⟩
  | rx => exact ⟨by simp [Queue.close], h.typed, by simp [Queue.close, h.ordered, List.append_assoc],
      by simp [Queue.close, Rights.drop], by simp [Queue.close]⟩

inductive Status where | ok | wouldBlock | peerClosed | ioError
  deriving Repr, DecidableEq

structure Local where
  owned : Rights
  last : Option Value := none
  status : Status := .ok
  deriving Repr, DecidableEq

inductive Op where
  | send (blocking : Bool) (v : Value)
  | recv (blocking : Bool) (kind : Kind)
  | close (side : Side)
  | matches (v : Value)
  | wasClosed
  deriving Repr, DecidableEq

private def bothOut (t : Rights) : Option (Option Rights × Option Rights) := some (some t, some t)

def rules (kind : Kind) : Language.Rules Rights Op Rights where
  prim
    | .send _ v, t => if t.tx && v.kind == kind then bothOut t else none
    | .recv _ want, t => if t.rx && want == kind then bothOut t else none
    | .close side, t => if t.has side then some (some (t.drop side), none) else none
    | .matches _, t | .wasClosed, t => bothOut t
  split mask t := some (t.left mask, t.right mask)
  join _ l r := some (l.union r)
  fits s t := decide (s = t)

private def noRoom (b : Bool) (x : Local) (q : Queue) : Effect Local Queue :=
  if b then .wait else .next false {x with status := .wouldBlock} q

/-- The raw send writes the supplied value. A wrong-kind packet can therefore
    reach a real consumer if the source checker is bypassed. An external false
    response models an I/O failure before an enqueue or dequeue commits. -/
def raw (capacity : Nat) (op : Op) (x : Local) (q : Queue) (ioOK : Bool) :
    Option (Effect Local Queue) :=
  match op with
  | .send blocking v =>
    if !(x.owned.tx && q.ends.tx) then none else
    if !q.ends.rx then some (.next false {x with status := .peerClosed} q) else
    if !ioOK then some (.next false {x with status := .ioError} q) else
    if q.pending.length < capacity then some (.next true {x with status := .ok} (q.push v))
    else some (noRoom blocking x q)
  | .recv blocking want =>
    if !(x.owned.rx && q.ends.rx) then none else
    if !ioOK then some (.next false {x with status := .ioError} q) else
    match q.pending with
    | [] => if q.ends.tx then some (noRoom blocking x q) else
        some (.next false {x with status := .peerClosed} q)
    | v :: tail =>
      if v.kind = want then some (.next true {x with last := some v, status := .ok} (q.pop v tail))
      else none
  | .close side =>
    if x.owned.has side && q.ends.has side then
      some (.next true {x with owned := x.owned.drop side, status := .ok} (q.close side))
    else none
  | .matches v => some (.next (x.last == some v) x q)
  | .wasClosed => some (.next (x.status == .peerClosed) x q)

def runtime (capacity : Nat) : Language.Runtime Local Op Rights Bool Queue where
  prim := raw capacity
  split mask x := some ({x with owned := x.owned.left mask}, {x with owned := x.owned.right mask})
  join _ l r := some {r with owned := l.owned.union r.owned}

structure Fits (k : Kind) (d t : Rights) (x : Local) (g : Queue) : Prop where
  shape : x.owned = t
  subset : ∀ s, t.has s = true → d.has s = true
  link : ∀ s, d.has s = true → g.ends.has s = t.has s
  payload : ∀ v, x.last = some v → v.kind = k

def Acts (d : Rights) (g h : Queue) : Prop :=
  ∀ side, d.has side = false → g.ends.has side = h.ends.has side

def Tolerates (d : Rights) (g h : Queue) : Prop :=
  ∀ side, d.has side = true → g.ends.has side = h.ends.has side

def model (kind : Kind) (capacity : Nat) : Language.Model Rights Rights Local Rights Queue where
  rep := Fits kind
  world := Valid kind capacity
  family mask d l r := l = d.left mask ∧ r = d.right mask
  acts := Acts
  tolerates := Tolerates

private theorem available (h : Fits k d t x g) (s : Side) (own : t.has s = true) :
    x.owned.has s = true ∧ g.ends.has s = true :=
  ⟨h.shape ▸ own, (h.link s (h.subset s own)).trans own⟩

@[simp] theorem close_ends (g : Queue) (s : Side) :
    (g.close s).ends = g.ends.drop s := by cases s <;> rfl

private theorem close_fits (fit : Fits k d t x g) (s : Side) :
    Fits k d (t.drop s) {x with owned := x.owned.drop s, status := .ok} (g.close s) := by
  refine ⟨by simp [fit.shape], ?_, ?_, fit.payload⟩
  · intro j mem
    by_cases eq : s = j
    · simp [eq] at mem
    · exact fit.subset j (by simpa [eq] using mem)
  · intro j mem
    simp [fit.link j mem]

private theorem close_acts (fit : Fits k d t x g) (own : t.has s = true) :
    Acts d g (g.close s) := by
  intro j outside
  have other : s ≠ j := by
    intro eq
    have inside := fit.subset s own
    simp_all
  simp [other]

private def Safe (k : Kind) (n : Nat) (d : Rights) (g : Queue)
    (outs : Option Rights × Option Rights) (eff : Option (Effect Local Queue)) : Prop :=
  eff = some .wait ∨ ∃ b y h u, eff = some (.next b y h) ∧
    Language.pick outs b = some u ∧ Fits k d u y h ∧ Valid k n h ∧ Acts d g h

private theorem same (fit : Fits k d t x g) (good : Valid k n g) (b : Bool) (status : Status) :
    Safe k n d g (some t, some t) (some (.next b {x with status := status} g)) :=
  .inr ⟨b, _, g, t, rfl, by cases b <;> rfl,
    ⟨fit.shape, fit.subset, fit.link, fit.payload⟩, good, fun _ _ => rfl⟩

private theorem backpressure (fit : Fits k d t x g) (good : Valid k n g) (blocking : Bool) :
    Safe k n d g (some t, some t) (some (noRoom blocking x g)) := by
  cases blocking with
  | true => exact .inl rfl
  | false => exact same fit good false .wouldBlock

private theorem prim_safe (typed : (rules k).prim op t = some outs) (fit : Fits k d t x g)
    (good : Valid k n g) (e : Bool) : Safe k n d g outs (raw n op x g e) := by
  cases op with
  | send blocking v =>
    obtain ⟨parts, rfl⟩ : (t.tx = true ∧ v.kind = k) ∧ (some t, some t) = outs := by
      simpa [rules, bothOut] using typed
    obtain ⟨hx, hg⟩ := available fit .tx parts.1
    change x.owned.tx = true at hx
    change g.ends.tx = true at hg
    cases peer : g.ends.rx with
    | false => simpa [raw, hx, hg, peer] using same fit good false .peerClosed
    | true =>
      cases e with
      | false => simpa [raw, hx, hg, peer] using same fit good false .ioError
      | true =>
        by_cases room : g.pending.length < n
        · simp only [raw, hx, hg, peer, Bool.and_self, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, room]
          exact .inr ⟨true, _, _, t, rfl, rfl,
            ⟨fit.shape, fit.subset, fit.link, fit.payload⟩, push_valid good peer room parts.2,
            fun _ _ => rfl⟩
        · simpa [raw, hx, hg, peer, room] using backpressure fit good blocking
  | recv blocking want =>
    obtain ⟨parts, rfl⟩ : (t.rx = true ∧ want = k) ∧ (some t, some t) = outs := by
      simpa [rules, bothOut] using typed
    obtain ⟨hx, hg⟩ := available fit .rx parts.1
    change x.owned.rx = true at hx
    change g.ends.rx = true at hg
    cases e with
    | false => simpa [raw, hx, hg] using same fit good false .ioError
    | true =>
      cases front : g.pending with
      | nil =>
        cases peer : g.ends.tx with
        | false => simpa [raw, hx, hg, front, peer] using same fit good false .peerClosed
        | true => simpa [raw, hx, hg, front, peer] using backpressure fit good blocking
      | cons v tail =>
        obtain ⟨preserved, item⟩ := pop_valid good front
        have aligned : v.kind = want := item.trans parts.2.symm
        simp only [raw, hx, hg, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          front, aligned]
        refine .inr ⟨true, _, _, t, rfl, rfl,
          ⟨fit.shape, fit.subset, fit.link, ?_⟩, preserved, fun _ _ => rfl⟩
        intro w eq
        exact Option.some.inj eq ▸ item
  | close s =>
    cases own : t.has s with
    | false => simp [rules, own] at typed
    | true =>
      simp [rules, own] at typed
      subst outs
      obtain ⟨hx, hg⟩ := available fit s own
      simp [raw, hx, hg]
      exact .inr ⟨true, _, _, _, rfl, rfl, close_fits fit s, close_valid good s, close_acts fit own⟩
  | «matches» v =>
    simp [rules, bothOut] at typed
    subst outs
    exact .inr ⟨_, x, g, t, rfl, by simp [Language.pick], fit, good, fun _ _ => rfl⟩
  | wasClosed =>
    simp [rules, bothOut] at typed
    subst outs
    exact .inr ⟨_, x, g, t, rfl, by simp [Language.pick], fit, good, fun _ _ => rfl⟩

theorem send_ends {cap blocking value x q e b y h}
    (ran : raw cap (.send blocking value) x q e = some (.next b y h)) : h.ends = q.ends := by
  simp only [raw, noRoom] at ran
  repeat' split at ran
  all_goals cases ran <;> rfl

theorem recv_ends {cap blocking want x q e b y h}
    (ran : raw cap (.recv blocking want) x q e = some (.next b y h)) : h.ends = q.ends := by
  simp only [raw, noRoom] at ran
  repeat' split at ran
  all_goals cases ran <;> rfl

/-- The successful raw receive returns the actual head of the FIFO and removes
    precisely that head. This exposes the data coupling to an ordinary register. -/
theorem recv_front {cap blocking want x q e y h}
    (ran : raw cap (.recv blocking want) x q e = some (.next true y h)) :
    ∃ v tail, q.pending = v :: tail ∧ y.last = some v ∧ v.kind = want ∧ h = q.pop v tail := by
  cases gate : x.owned.rx && q.ends.rx <;> cases e <;> simp [raw, gate] at ran
  cases front : q.pending with
  | nil =>
    cases ht : q.ends.tx <;> cases blocking <;> simp [front, ht, noRoom] at ran
  | cons v tail =>
    by_cases kind : v.kind = want
    · simp [front, kind] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨v, tail, rfl, rfl, kind, rfl⟩
    · simp [front, kind] at ran

theorem recv_word {cap blocking x q e y h}
    (ran : raw cap (.recv blocking .word) x q e = some (.next true y h)) :
    ∃ v, y.last = some (.word v) := by
  obtain ⟨v, _, _, last, kind, _⟩ := recv_front ran
  cases v <;> simp [Value.kind] at kind
  exact ⟨_, last⟩

private theorem left_parts {d mask : Rights} {side : Side} (h : (d.left mask).has side = true) :
    d.has side = true ∧ mask.has side = true := by simpa using h

private theorem right_parts {d mask : Rights} {side : Side} (h : (d.right mask).has side = true) :
    d.has side = true ∧ mask.has side = false := by simpa using h

private theorem split_left (a : Fits k d t x g) (mask : Rights) :
    Fits k (d.left mask) (t.left mask) {x with owned := x.owned.left mask} g := by
  refine ⟨by simp [a.shape], ?_, ?_, a.payload⟩
  · intro side
    simp only [Rights.has_left, Bool.and_eq_true]
    exact fun ⟨ht, hm⟩ => ⟨a.subset side ht, hm⟩
  · intro side
    simp only [Rights.has_left, Bool.and_eq_true]
    exact fun ⟨hd, hm⟩ => by simpa [hm] using a.link side hd

private theorem split_right (a : Fits k d t x g) (mask : Rights) :
    Fits k (d.right mask) (t.right mask) {x with owned := x.owned.right mask} g := by
  refine ⟨by simp [a.shape], ?_, ?_, a.payload⟩
  · intro side
    simp only [Rights.has_right, Bool.and_eq_true]
    exact fun ⟨ht, hm⟩ => ⟨a.subset side ht, hm⟩
  · intro side
    simp only [Rights.has_right, Bool.and_eq_true]
    exact fun ⟨hd, hm⟩ => by simpa [hm] using a.link side hd

private theorem merge_fits (hl : Fits k (d.left mask) l x g) (hr : Fits k (d.right mask) r y g) :
    Fits k d (l.union r) {y with owned := x.owned.union y.owned} g := by
  refine ⟨by simp [hl.shape, hr.shape], ?_, ?_, hr.payload⟩
  · intro side own
    rcases (Bool.or_eq_true_iff.mp (by simpa using own)) with left | right
    · exact (left_parts (hl.subset side left)).1
    · exact (right_parts (hr.subset side right)).1
  · intro side own
    cases choice : mask.has side with
    | false =>
      have noLeft : l.has side = false := by
        cases h : l.has side with
        | false => rfl
        | true => simp_all [(left_parts (hl.subset side h)).2]
      have inside : (d.right mask).has side = true := by simp [own, choice]
      simpa [noLeft] using hr.link side inside
    | true =>
      have noRight : r.has side = false := by
        cases h : r.has side with
        | false => rfl
        | true => simp_all [(right_parts (hr.subset side h)).2]
      have inside : (d.left mask).has side = true := by simp [own, choice]
      simpa [noRight] using hl.link side inside

theorem laws (k : Kind) (n : Nat) : Language.Laws (rules k) (runtime n) (model k n) where
  widen := by
    intro d s t x g le fit
    obtain rfl : s = t := by simpa [rules] using le
    exact fit
  refl := fun _ _ _ _ => rfl
  stable := by
    intro d t x g h respect fit
    exact ⟨fit.shape, fit.subset, fun s m => (respect s m).symm.trans (fit.link s m), fit.payload⟩
  descend := by
    intro mask d l r g h partition respect
    obtain ⟨rfl, rfl⟩ := partition
    exact ⟨fun side owns => respect side (left_parts owns).1,
      fun side owns => respect side (right_parts owns).1⟩
  left := by
    intro mask d l r g h partition writes
    obtain ⟨rfl, rfl⟩ := partition
    refine ⟨fun side outside => writes side (by simp [outside]), ?_⟩
    intro side member
    have off : mask.has side = false := (right_parts member).2
    exact writes side (by simp [off])
  right := by
    intro mask d l r g h partition writes
    obtain ⟨rfl, rfl⟩ := partition
    refine ⟨fun side outside => writes side (by simp [outside]), ?_⟩
    intro side member
    have on : mask.has side = true := (left_parts member).2
    exact writes side (by simp [on])
  primitive := fun ok fit well => prim_safe ok fit well _
  partition := by
    intro mask d t l r x g cut fit _
    obtain ⟨rfl, rfl⟩ : t.left mask = l ∧ t.right mask = r := by simpa [rules] using cut
    exact ⟨_, _, _, _, rfl, ⟨rfl, rfl⟩, split_left fit _, split_right fit _⟩
  recombine := by
    intro mask d a b l r t x y g join domains hx hy _
    obtain ⟨rfl, rfl⟩ := domains
    obtain rfl : l.union r = t := by simpa [rules] using join
    exact ⟨_, rfl, merge_fits hx hy⟩

def start : Local := {owned := .both}

theorem start_fits (k : Kind) : Fits k .both .both start {} :=
  ⟨rfl, fun _ h => h, fun _ _ => rfl, fun _ h => nomatch h⟩

/-- All prefixes of any accepted channel program preserve FIFO order and packet
    kind. If both exit signatures relinquish the endpoints, every returned
    execution has closed both ends and accounted for the entire sent sequence. -/
theorem checked_channel (p : Language.Program Rights Op Rights) (k : Kind) (capacity : Nat)
    (checked : Language.check (rules k) p = true) (found : p[f]? = some proc)
    (entry : proc.entry = .both) (exits : proc.exits = ({}, {}))
    (turns : List (Language.Turn Bool)) :
    ∃ m g, Language.run (runtime capacity) (Language.erase p) (.active f 0 start) {} turns =
        some (m, g) ∧ Valid k capacity g ∧
      ∀ b x, m.result? = some (b,x) → g.ends = {} ∧ g.pending = [] ∧
        g.sent = g.received ++ g.discarded := by
  have initial : Fits k .both proc.entry start {} := by rw [entry]; exact start_fits k
  obtain ⟨m, g, run, _, valid, result⟩ := Language.checked_run (laws k capacity) checked found
    initial (initial_valid k capacity) turns
  refine ⟨m, g, run, valid, ?_⟩
  intro b x stop
  have fit : Fits k .both {} x g := by simpa [exits, Language.pick] using result b x stop
  have tx : g.ends.tx = false := fit.link .tx rfl
  have rx : g.ends.rx = false := fit.link .rx rfl
  have closed : g.ends = {} := by cases h : g.ends; simp_all
  have empty := valid.drained rx
  exact ⟨closed, empty, by simpa [empty] using valid.ordered⟩

namespace Examples

private def sender : Language.Proc Rights Op Rights where
  entry := .sender
  exits := ({}, {})
  blocks := [
    (.sender, .prim (.send true (.word 11)) 1 4),
    (.sender, .prim (.send true (.word 29)) 2 4),
    (.sender, .prim (.close .tx) 3 3), ({}, .ret true),
    (.sender, .prim (.close .tx) 5 5), ({}, .ret false)]

private def receiver : Language.Proc Rights Op Rights where
  entry := .receiver
  exits := ({}, {})
  blocks := [
    (.receiver, .prim (.recv true .word) 1 5),
    (.receiver, .prim (.matches (.word 11)) 2 5),
    (.receiver, .prim (.recv true .word) 3 5),
    (.receiver, .prim (.matches (.word 29)) 4 5),
    (.receiver, .prim (.close .rx) 6 6), (.receiver, .prim (.close .rx) 7 7),
    ({}, .ret true), ({}, .ret false)]

private def parent : Language.Proc Rights Op Rights where
  entry := .both
  exits := ({}, {})
  blocks := [(.both, .fork .sender 1 2 1 2), ({}, .ret true), ({}, .ret false)]

private def relay : Language.Program Rights Op Rights := [parent, sender, receiver]
example : Language.check (rules .word) relay = true := rfl

private def rootTurn : Language.Turn Bool := {env := true}
private def tx : Language.Turn Bool := {path := [true], env := true}
private def rx : Language.Turn Bool := {path := [false], env := true}
private def run (turns : List (Language.Turn Bool)) :=
  Language.run (runtime 1) (Language.erase relay) (.active 0 0 start) {} turns

-- Scheduling a receive before the first send, or a second send while full,
-- leaves the machine and shared queue exactly at the previous point.
example : run [rootTurn, rx] = run [rootTurn] := rfl
example : run [rootTurn, rx, tx, tx] = run [rootTurn, rx, tx] := rfl

private def delivered := [rootTurn, rx, tx, tx, rx, rx, tx, tx, tx, rx, rx, rx, rx, rootTurn, rootTurn]
private def observe (out : Language.Machine Local Rights × Queue) :=
  (out.1.result?.map Prod.fst, out.2.ends, out.2.sent, out.2.received, out.2.discarded)
example : (run delivered).map observe =
    some (some true, {}, [.word 11, .word 29], [.word 11, .word 29], []) := rfl

-- A failed receive closes its end with data queued. The sender observes closure
-- when it attempts the second send. Both workers' failure exits close their ends.
private def failed := [rootTurn, tx, {rx with env := false}, rx, rx, tx, tx, tx, rootTurn, rootTurn]
example : (run failed).map observe =
    some (some false, {}, [.word 11], [], [.word 11]) := rfl

private def full := ({} : Queue).push (.word 11)
example : raw 1 (.send false (.word 29)) {owned := .sender} full true =
    some (.next false {owned := .sender, status := .wouldBlock} full) := rfl
example : raw 1 (.recv false .word) {owned := .receiver} {} true =
    some (.next false {owned := .receiver, status := .wouldBlock} {}) := rfl

-- Bypassing the checker writes a real wrong-kind packet, causing the receiving
-- instruction to fault. Reuse after closing the sole sender is also rejected.
private def wrong : Language.Proc Rights Op Rights :=
  {sender with blocks := (.sender, .prim (.send true (.bit false)) 1 4) :: sender.blocks.tail}
private def unsafeImage := Language.erase [parent, wrong, receiver]
example : Language.check (rules .word) [parent, wrong, receiver] = false := rfl
example : Language.run (runtime 1) unsafeImage (.active 0 0 start) {} [rootTurn, tx, rx] = none := rfl
example : (rules .word).prim (.send true (.word 5)) {} = none ∧
    raw 1 (.send true (.word 5)) {owned := {}} (({} : Queue).close .tx) true = none := ⟨rfl, rfl⟩

end Examples
end Colang.Channel
