import Vive.Channel

/-! A successful socketpair yields two independent FD owners over two ordered
    byte streams. Each kernel call transfers an arbitrary positive prefix,
    reports an error, or waits. Half-close ends one stream and keeps the FD.
    The close log and byte histories are observations used in the proof. -/
namespace Vive.Socket

open Channel (Rights Side)
open Language (Effect)

def peer : Side → Side | .tx => .rx | .rx => .tx
@[simp] theorem peer_peer (s : Side) : peer (peer s) = s := by cases s <;> rfl
@[simp] theorem peer_ne (s : Side) : peer s ≠ s := by cases s <;> decide
@[simp] theorem self_ne_peer (s : Side) : s ≠ peer s := by cases s <;> decide

structure Stream where
  fin : Bool := false
  sent : List UInt8 := []
  pending : List UInt8 := []
  received : List UInt8 := []
  discarded : List UInt8 := []
  deriving Repr, DecidableEq

def Stream.push (q : Stream) (bytes : List UInt8) : Stream :=
  {q with sent := q.sent ++ bytes, pending := q.pending ++ bytes}

def Stream.read (q : Stream) (n : Nat) : Stream :=
  {q with pending := q.pending.drop n, received := q.received ++ q.pending.take n}

def Stream.seal (q : Stream) : Stream := {q with fin := true}
def Stream.abandon (q : Stream) : Stream :=
  {q with pending := [], discarded := q.pending ++ q.discarded}

structure Ordered (canRead : Bool) (q : Stream) : Prop where
  bytes : q.sent = q.received ++ q.pending ++ q.discarded
  openReader : canRead = true → q.discarded = []
  closedReader : canRead = false → q.pending = []

private theorem push_ordered (good : Ordered true q) (packet : List UInt8) : Ordered true (q.push packet) :=
  ⟨by simp [Stream.push, good.bytes, good.openReader rfl, List.append_assoc],
   fun _ => good.openReader rfl, by simp⟩

private theorem read_ordered (good : Ordered canRead q) (n : Nat) : Ordered canRead (q.read n) := by
  refine ⟨?_, good.openReader, ?_⟩
  · change q.sent = (q.received ++ q.pending.take n) ++ q.pending.drop n ++ q.discarded
    simp [good.bytes, List.append_assoc, ← List.append_assoc (q.pending.take n)]
  · intro h
    simp [Stream.read, good.closedReader h]

private theorem seal_ordered (h : Ordered openFD q) : Ordered openFD q.seal :=
  ⟨h.bytes, h.openReader, h.closedReader⟩

private theorem abandon_ordered (h : Ordered openFD q) : Ordered false q.abandon :=
  ⟨by simp [Stream.abandon, h.bytes, List.append_assoc], by simp, by simp [Stream.abandon]⟩

structure Pair where
  ends : Rights := .both
  forward : Stream := {}
  reverse : Stream := {}
  closes : List Side := []
  deriving Repr, DecidableEq

def Pair.wire (g : Pair) : Side → Stream | .tx => g.forward | .rx => g.reverse

def Pair.setWire (g : Pair) (s : Side) (q : Stream) : Pair :=
  match s with | .tx => {g with forward := q} | .rx => {g with reverse := q}

@[simp] theorem set_ends (g : Pair) (s : Side) (q : Stream) : (g.setWire s q).ends = g.ends := by cases s <;> rfl
@[simp] theorem set_closes (g : Pair) (s : Side) (q : Stream) : (g.setWire s q).closes = g.closes := by cases s <;> rfl
@[simp] theorem set_wire (g : Pair) (s j : Side) (q : Stream) :
    (g.setWire s q).wire j = if s = j then q else g.wire j := by cases s <;> cases j <;> rfl

/-- The fd drops its own write half and discards undelivered input. It leaves
    data already sent to the other end available for that end to drain. -/
def Pair.close (g : Pair) (s : Side) : Pair :=
  let streams := (g.setWire s (g.wire s).seal).setWire (peer s) (g.wire (peer s)).abandon
  {streams with ends := g.ends.drop s, closes := s :: g.closes}

@[simp] theorem close_wire (g : Pair) (s : Side) : (g.close s).wire s = (g.wire s).seal := by cases s <;> rfl
@[simp] theorem close_other (g : Pair) (s : Side) : (g.close s).wire (peer s) = (g.wire (peer s)).abandon := by cases s <;> rfl
@[simp] theorem close_ends (g : Pair) (s : Side) : (g.close s).ends = g.ends.drop s := rfl

structure Valid (g : Pair) : Prop where
  stream : ∀ s, Ordered (g.ends.has (peer s)) (g.wire s)
  receipts : ∀ s, g.closes.count s = if g.ends.has s then 0 else 1

theorem initial_valid : Valid {} :=
  ⟨fun s => by cases s <;> constructor <;> simp [Pair.wire, Rights.both, Rights.has, peer], fun s => by cases s <;> rfl⟩

private theorem set_valid (h : Valid g) (s : Side) (q : Stream)
    (qok : Ordered (g.ends.has (peer s)) q) : Valid (g.setWire s q) := by
  refine ⟨?_, by simpa using h.receipts⟩
  intro j
  by_cases eq : s = j
  · subst j; simpa using qok
  · simpa [eq] using h.stream j

private theorem close_valid (h : Valid g) (openFD : g.ends.has s = true) : Valid (g.close s) := by
  constructor
  · intro j
    by_cases eq : s = j
    · subst j; simpa using seal_ordered (h.stream s)
    · have opposite : peer s = j := by cases s <;> cases j <;> simp_all [peer]
      subst j
      simpa using abandon_ordered (h.stream (peer s))
  · intro j
    by_cases eq : s = j
    · subst j; simp [Pair.close, openFD, h.receipts]
    · simp [Pair.close, h.receipts, eq, Ne.symm eq]

inductive Event where
  | ready (grant : Nat)
  | interrupted | ioError | cancel
  deriving DecidableEq, Repr

inductive Status where
  | ok | eof | brokenPipe | ioError | canceled
  deriving DecidableEq, Repr

structure Local where
  owned : Rights := .both
  todo : List UInt8 := []
  input : List UInt8 := []
  status : Status := .ok
  deriving Repr, DecidableEq

inductive Op where
  | prepare (bytes : List UInt8)
  | reply
  | more
  | equalsInput (want : List UInt8)
  | wasEOF
  | send (side : Side)
  | recv (side : Side) (limit : Nat)
  | shutdownWrite (side : Side)
  | close (side : Side)
  deriving Repr, DecidableEq

def rules : Language.Rules Rights Op Rights where
  prim
    | .prepare _, t | .reply, t => some (some t, none)
    | .more, t | .wasEOF, t | .equalsInput _, t => Language.unchanged t
    | .send s, t | .shutdownWrite s, t => if t.has s then Language.unchanged t else none
    | .recv s n, t => if t.has s && decide (0 < n) then Language.unchanged t else none
    | .close s, t => if t.has s then Language.unchanged (t.drop s) else none
  split := (Channel.rules .word).split
  join := (Channel.rules .word).join
  fits := (Channel.rules .word).fits

private def failed (x : Local) (g : Pair) (why : Status) : Effect Local Pair :=
  .next false {x with status := why} g

/-- EINTR has committed no bytes. A positive grant permits at most that
    many bytes. An unavailable nonblocking direction stutters. A cancel
    request at a call boundary selects that call's error continuation. -/
private def attempt (x : Local) (g : Pair) (e : Event) (ready : Nat → Effect Local Pair) : Effect Local Pair :=
  match e with
  | .interrupted => .wait
  | .cancel => failed x g .canceled
  | .ioError => failed x g .ioError
  | .ready n => ready n

def canUse (x : Local) (g : Pair) (s : Side) := x.owned.has s && g.ends.has s

private def sending (s : Side) (x : Local) (g : Pair) (grant : Nat) : Effect Local Pair :=
  if (g.wire s).fin || !(g.ends.has (peer s)) then failed x g .brokenPipe
  else if grant = 0 then .wait
  else .next true {x with todo := x.todo.drop grant, status := .ok}
    (g.setWire s ((g.wire s).push (x.todo.take grant)))

private def receiving (s : Side) (limit : Nat) (x : Local) (g : Pair) (grant : Nat) : Effect Local Pair :=
  let q := g.wire (peer s)
  if q.pending.isEmpty then
    if q.fin || !(g.ends.has (peer s)) then failed x g .eof else .wait
  else if grant = 0 then .wait else
    let n := min limit grant
    .next true {x with input := x.input ++ q.pending.take n, status := .ok}
      (g.setWire (peer s) (q.read n))

def raw (op : Op) (x : Local) (g : Pair) (e : Event) : Option (Effect Local Pair) :=
  match op with
  | .prepare bytes => some (.next true {x with todo := bytes} g)
  | .reply => some (.next true {x with todo := x.input} g)
  | .more => some (.next (!x.todo.isEmpty) x g)
  | .wasEOF => some (.next (x.status == .eof) x g)
  | .equalsInput want => some (.next (x.input == want) x g)
  | .send s => if canUse x g s then some (attempt x g e (sending s x g)) else none
  | .recv s n => if canUse x g s && decide (0 < n) then some (attempt x g e (receiving s n x g)) else none
  | .shutdownWrite s => if canUse x g s then some (attempt x g e (fun _ =>
       .next true {x with status := .ok} (g.setWire s (g.wire s).seal))) else none
  | .close s => if canUse x g s then
      -- On this Linux adapter a late close diagnostic still consumes the FD.
      let ok := match e with | .ready _ => true | _ => false
      some (.next ok {x with owned := x.owned.drop s, status := if ok then .ok else .ioError} (g.close s))
    else none

def runtime : Language.Runtime Local Op Rights Event Pair where
  prim := raw
  split mask x := some ({x with owned := x.owned.left mask}, {x with owned := x.owned.right mask})
  join _ x y := some {y with owned := x.owned.union y.owned}

/-- Reuse the endpoint partition of Channel for FD ownership. The kernel byte
    histories and the descriptor close ledger have their own invariant. -/
private def ticket (x : Local) : Channel.Local := {owned := x.owned}
private def table (g : Pair) : Channel.Queue := {ends := g.ends}
abbrev Fits (d t : Rights) (x : Local) (g : Pair) := Channel.Fits .word d t (ticket x) (table g)
abbrev Acts (d : Rights) (g h : Pair) := Channel.Acts d (table g) (table h)

def model : Language.Model Rights Rights Local Rights Pair where
  rep := Fits
  world := Valid
  family := (Channel.model .word 0).family
  acts := Acts
  tolerates d g h := Channel.Tolerates d (table g) (table h)

private theorem usable (fit : Fits d t x g) (own : t.has s = true) :
    canUse x g s = true ∧ g.ends.has s = true := by
  have a : x.owned = t := fit.shape
  have b : g.ends.has s = t.has s := fit.link s (fit.subset s own)
  simp [canUse, a, b, own]

private theorem table_valid (g : Pair) : Channel.Valid .word 0 (table g) := by
  constructor <;> simp [table]

private def Safe (outs : Option Rights × Option Rights) (d : Rights) (g : Pair)
    (op : Option (Effect Local Pair)) : Prop :=
  op = some .wait ∨ ∃ b y h u, op = some (.next b y h) ∧
    Language.pick outs b = some u ∧ Fits d u y h ∧ Valid h ∧ Acts d g h

private theorem unchanged (fit : Fits d t x g) (y : Local) (owns : y.owned = x.owned)
    (good : Valid h) (ends : h.ends = g.ends) (b : Bool) :
    Safe (some t, some t) d g (some (.next b y h)) := by
  refine .inr ⟨b, y, h, t, rfl, by cases b <;> rfl, ?_, good, ?_⟩
  · change Channel.Fits .word d t (ticket y) (table h)
    have localEq : ticket y = ticket x := by simp [ticket, owns]
    have globalEq : table h = table g := by simp [table, ends]
    rwa [localEq, globalEq]
  · intro s _; simp [table, ends]

private theorem attempt_safe (fit : Fits d t x g) (good : Valid g) (e : Event)
    (ready : Nat → Effect Local Pair) (ok : ∀ n, Safe (some t, some t) d g (some (ready n))) :
    Safe (some t, some t) d g (some (attempt x g e ready)) := by
  cases e with
  | interrupted => exact .inl rfl
  | cancel => exact unchanged fit {x with status := .canceled} rfl good rfl false
  | ioError => exact unchanged fit {x with status := .ioError} rfl good rfl false
  | ready n => exact ok n

private theorem prim_safe (typed : rules.prim op t = some outs) (fit : Fits d t x g) (good : Valid g)
    (e : Event) : Safe outs d g (raw op x g e) := by
  cases op with
  | prepare _ | reply =>
    obtain rfl : (some t, none) = outs := by simpa [rules] using typed
    exact .inr ⟨true, _, _, _, rfl, rfl, fit, good, fun _ _ => rfl⟩
  | more | wasEOF | equalsInput _ =>
    obtain rfl : (some t, some t) = outs := by simpa [rules, Language.unchanged] using typed
    exact unchanged fit x rfl good rfl _
  | send s =>
    obtain ⟨owned, rfl⟩ : t.has s = true ∧ (some t, some t) = outs := by simpa [rules, Language.unchanged] using typed
    simp [raw, (usable fit owned).1]
    apply attempt_safe fit good
    intro n
    unfold sending
    split
    · exact unchanged fit {x with status := .brokenPipe} rfl good rfl false
    next openStream =>
      split
      · exact .inl rfl
      · have opened : g.ends.has (peer s) = true := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr openStream)).2
        have order := good.stream s
        rw [opened] at order
        have next := push_ordered order (x.todo.take n)
        exact unchanged fit {x with todo := x.todo.drop n, status := .ok} rfl (set_valid good s _ (by simpa [opened] using next)) (set_ends ..) true
  | recv s limit =>
    obtain ⟨⟨owned, positive⟩, rfl⟩ :
        (t.has s = true ∧ 0 < limit) ∧ (some t, some t) = outs := by simpa [rules, Language.unchanged] using typed
    simp [raw, (usable fit owned).1, positive]
    apply attempt_safe fit good
    intro n
    simp only [receiving]
    split
    · split
      · exact unchanged fit {x with status := .eof} rfl good rfl false
      · exact .inl rfl
    · split
      · exact .inl rfl
      · exact unchanged fit {x with input := x.input ++ (g.wire (peer s)).pending.take (min limit n), status := .ok} rfl
          (set_valid good (peer s) _ (read_ordered (good.stream _) _)) (set_ends ..) true
  | shutdownWrite s =>
    obtain ⟨owned, rfl⟩ : t.has s = true ∧ (some t, some t) = outs := by simpa [rules, Language.unchanged] using typed
    simp [raw, (usable fit owned).1]
    apply attempt_safe fit good
    intro _
    exact unchanged fit {x with status := .ok} rfl (set_valid good s _ (seal_ordered (good.stream _))) (set_ends ..) true
  | close s =>
    obtain ⟨owned, rfl⟩ : t.has s = true ∧ (some (t.drop s), some (t.drop s)) = outs := by
      simpa [rules, Language.unchanged] using typed
    obtain ⟨useFD, opened⟩ := usable fit owned
    have shape : x.owned = t := fit.shape
    let b := match e with | .ready _ => true | _ => false
    let y : Local := {x with owned := x.owned.drop s, status := if b then .ok else .ioError}
    have rep : Fits d (t.drop s) y (g.close s) := by
      refine ⟨by simp [y, ticket, shape], ?_, ?_, by simp [ticket]⟩
      · intro j member
        by_cases eq : s = j
        · simp [eq] at member
        · exact fit.subset j (by simpa [eq] using member)
      · intro j inside
        have eq : g.ends.has j = t.has j := fit.link j inside
        simp [table, eq]
    have act : Acts d g (g.close s) := by
      intro j outside
      have other : s ≠ j := by intro eq; subst j; simp_all [fit.subset s owned]
      simp [table, other]
    exact .inr ⟨b, y, g.close s, t.drop s, by simp [raw, useFD, b, y],
      by cases b <;> rfl, rep, close_valid good opened, act⟩

theorem laws : Language.Laws rules runtime model where
  widen := fun le fit => (Channel.laws .word 0).widen le fit
  refl := fun _ _ _ _ => rfl
  stable := fun guard fit => (Channel.laws .word 0).stable guard fit
  descend := fun family guard => (Channel.laws .word 0).descend family guard
  left := fun family act => (Channel.laws .word 0).left family act
  right := fun family act => (Channel.laws .word 0).right family act
  primitive := fun ok fit good => prim_safe ok fit good _
  partition := by
    intro mask d t l r x g cut fit _
    obtain ⟨y,z,a,b,raw,fam,hy,hz⟩ := (Channel.laws .word 0).partition cut fit (table_valid g)
    cases raw
    exact ⟨_, _, a, b, rfl, fam, hy, hz⟩
  recombine := by
    intro mask d a b l r t x y g join fam hx hy _
    obtain ⟨z,raw,rep⟩ := (Channel.laws .word 0).recombine join fam hx hy (table_valid g)
    cases raw
    exact ⟨_, rfl, rep⟩

theorem send_suffix (ok : canUse x g s = true)
    (ran : raw (.send s) x g (.ready grant) = some (.next true y h)) :
    x.todo = x.todo.take grant ++ y.todo ∧
      h = g.setWire s ((g.wire s).push (x.todo.take grant)) := by
  simp only [raw, ok, if_true, attempt, sending] at ran
  repeat' split at ran
  all_goals cases ran <;> simp

theorem recv_prefix (ok : canUse x g s = true) (size : 0 < limit)
    (ran : raw (.recv s limit) x g (.ready grant) = some (.next true y h)) :
    let q := g.wire (peer s)
    y.input = x.input ++ q.pending.take (min limit grant) ∧
      h = g.setWire (peer s) (q.read (min limit grant)) := by
  simp only [raw, ok, size, decide_true, Bool.and_self, if_true, attempt, receiving] at ran
  repeat' split at ran
  all_goals cases ran <;> exact ⟨rfl,rfl⟩

/-- EOF from a positive-length receive follows draining all queued data and
    either write-half shutdown or peer close. Merely seeing no buffered bytes
    while the peer can still send makes the call wait. -/
theorem eof_after_drain (ok : canUse x g s = true) (size : 0 < limit)
    (ran : raw (.recv s limit) x g (.ready grant) = some (.next false y h)) :
    (g.wire (peer s)).pending = [] ∧
      ((g.wire (peer s)).fin = true ∨ g.ends.has (peer s) = false) ∧
      y.status = .eof ∧ h = g := by
  simp only [raw, ok, size, decide_true, Bool.and_self, if_true, attempt, receiving] at ran
  split at ran
  next empty =>
    split at ran
    next ended =>
      cases ran
      exact ⟨by simpa using empty, by simpa using ended, rfl, rfl⟩
    next => cases ran
  next => split at ran <;> cases ran

theorem half_close_keeps_fd (ok : canUse x g s = true) :
    raw (.shutdownWrite s) x g (.ready n) =
      some (.next true {x with status := .ok} (g.setWire s (g.wire s).seal)) ∧
    (g.setWire s (g.wire s).seal).ends = g.ends ∧
    (g.setWire s (g.wire s).seal).wire (peer s) = g.wire (peer s) := by
  simp [raw, ok, attempt]

/-- Both exits relinquish both descriptors. Each finite schedule preserves the
    order of the two byte streams. A full return, including a failed return,
    records exactly one close per descriptor and accounts for all sent bytes. -/
theorem checked_socketpair (p : Language.Program Rights Op Rights) (checked : Language.check rules p = true)
    (found : p[f]? = some proc) (entry : proc.entry = .both) (exits : proc.exits = ({}, {}))
    (turns : List (Language.Turn Event)) :
    ∃ m g, Language.run runtime (Language.erase p) (.active f 0 {}) {} turns = some (m,g) ∧
      Language.Typed rules model p .both g proc.exits m ∧ Valid g ∧
      ∀ b x, m.result? = some (b,x) → g.ends = {} ∧ ∀ s,
        g.closes.count s = 1 ∧ (g.wire s).pending = [] ∧
          (g.wire s).sent = (g.wire s).received ++ (g.wire s).discarded := by
  have initial : Fits .both proc.entry {} {} := by rw [entry]; exact Channel.start_fits _
  obtain ⟨m,g,ran,typed,valid,ret⟩ := Language.checked_run laws checked found initial initial_valid turns
  refine ⟨m,g,ran,typed,valid,?_⟩
  intro b x stopped
  have fit : Fits .both {} x g := by simpa [exits, Language.pick] using ret b x stopped
  have tx : g.ends.tx = false := fit.link .tx rfl
  have rx : g.ends.rx = false := fit.link .rx rfl
  have closed : g.ends = {} := by cases h : g.ends; simp_all
  refine ⟨closed, fun s => ?_⟩
  have none (j : Side) : g.ends.has j = false := by cases j <;> assumption
  have ordered := valid.stream s
  have empty := ordered.closedReader (none (peer s))
  exact ⟨by simpa [none] using valid.receipts s, empty, by simpa [empty] using ordered.bytes⟩

namespace Examples

private def frame : List UInt8 := [11,29]

private def client (payload : List UInt8) : Language.Proc Rights Op Rights where
  entry := .sender
  exits := ({}, {})
  blocks := [
    (.sender, .prim (.prepare payload) 1 1), (.sender, .prim .more 2 3),
    (.sender, .prim (.send .tx) 1 9), (.sender, .prim (.shutdownWrite .tx) 4 9),
    (.sender, .prim (.recv .tx 8) 4 5), (.sender, .prim .wasEOF 6 9),
    (.sender, .prim (.equalsInput frame) 7 9), (.sender, .prim (.close .tx) 8 10),
    ({}, .ret true), (.sender, .prim (.close .tx) 10 10), ({}, .ret false)]

private def server : Language.Proc Rights Op Rights where
  entry := .receiver
  exits := ({}, {})
  blocks := [
    (.receiver, .prim (.recv .rx 8) 0 1), (.receiver, .prim .wasEOF 2 8),
    (.receiver, .prim (.equalsInput frame) 3 8), (.receiver, .prim .reply 4 4),
    (.receiver, .prim .more 5 6), (.receiver, .prim (.send .rx) 4 8),
    (.receiver, .prim (.close .rx) 7 9), ({}, .ret true),
    (.receiver, .prim (.close .rx) 9 9), ({}, .ret false)]

private def parent : Language.Proc Rights Op Rights where
  entry := .both
  exits := ({}, {})
  blocks := [(.both, .fork .sender 1 2 1 2), ({}, .ret true), ({}, .ret false)]

def echo (payload : List UInt8) : Language.Program Rights Op Rights := [parent, client payload, server]
theorem echo_checked (payload : List UInt8) : Language.check rules (echo payload) = true := rfl

private def root : Language.Turn Event := {env := .ready 8}
private def tx := {root with path := [true]}
private def rx := {root with path := [false]}
private def short := [root, {rx with env := .interrupted}, tx, tx, {tx with env := .ready 1}, rx]
private def pump := (List.replicate 24 [tx,rx]).flatten

private def run (bytes : List UInt8) (schedule : List (Language.Turn Event)) :=
  Language.run runtime (Language.erase (echo bytes)) (.active 0 0 {}) {} schedule

private def observe (out : Language.Machine Local Rights × Pair) :=
  (out.1.result?.map Prod.fst, out.2.forward.sent, out.2.forward.received,
    out.2.reverse.received, out.2.closes.count .tx, out.2.closes.count .rx)

-- An interrupted receive consumes no bytes and retains its PC. A short
-- positive send advances its suffix, and recv(8) returns the single byte
-- presently available. The protocol later drains both streams and closes.
example : run frame [root, {rx with env := .interrupted}] = run frame [root] := rfl
example : (run frame short).map (fun out => out.2.forward.received) = some [11] := rfl
example : (run frame (short ++ pump)).map observe =
    some (some true,[11,29],[11,29],[11,29],1,1) := rfl

-- Early EOF truncates the frame. The receiver rejects it, closes its FD, and
-- the client takes its own failure path when it sees EOF without a reply.
example : (run [11] ([root] ++ pump)).map observe = some (some false,[11],[11],[],1,1) := rfl

-- Cancellation during the receive selects cleanup before the first send.
-- The sender then sees a broken pipe and also relinquishes its own FD.
example : (run frame ([root,{rx with env := .cancel},rx,rx] ++ pump)).map observe =
    some (some false,[],[],[],1,1) := rfl

-- A raw late close diagnostic still records one close. No retry is safe.
example : (raw (.close .tx) {owned := .sender} {} .ioError).map
    (fun e => match e with | .next ok l g => (ok,l.owned,g.closes) | .wait => (true,.both,[])) =
    some (false,{},[.tx]) := rfl

private def stale : Language.Proc Rights Op Rights := {client frame with
  blocks := (client frame).blocks.set 8 ({}, .prim (.send .tx) 10 10)}
example : Language.check rules [parent,stale,server] = false := rfl
example : raw (.send .tx) {owned := {}} (({} : Pair).close .tx) (.ready 1) = none := rfl

end Examples

end Vive.Socket
