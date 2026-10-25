import Colang.Link
import Colang.Channel
import Colang.System

/-!
The word bridge uses the same register representation as arithmetic, and the
same FIFO operation as a literal send/receive. Reading the register and
committing a send, or dequeuing and filling a writable register, is a single
language instruction. A wait makes no state change; an unsuccessful receive
leaves the destination register as it was.
-/
namespace Colang.LinkProgram

open Language

abbrev Ctx := System.Ctx × Channel.Rights
abbrev Local := System.State × Channel.Local
abbrev Shared := Unit × Channel.Queue
abbrev Cut := System.Cut × Channel.Rights
abbrev Event := Bool × Bool

inductive Op where
  | system (op : System.Op)
  | channel (op : Channel.Op)
  | sendWord (blocking : Bool) (source : Nat)
  | recvWord (blocking : Bool) (destination : Nat)
  deriving Repr

private abbrev baseRules := Link.rules System.rules (Channel.rules .word)
private abbrev baseRuntime (capacity : Nat) := Link.runtime System.runtime (Channel.runtime capacity)
abbrev model (capacity : Nat) := Link.model System.model (Channel.model .word capacity)

def rules : Rules Ctx Op Cut where
  split := baseRules.split
  join := baseRules.join
  fits := baseRules.fits
  prim
    | .system op, t => baseRules.prim (.inl op) t
    | .channel op, t => baseRules.prim (.inr op) t
    | .sendWord _ i, (hs, ch) =>
      if hs[i]? == some .word && ch.tx then some (some (hs,ch), some (hs,ch)) else none
    | .recvWord _ i, (hs, ch) =>
      if System.writable hs i && ch.rx then some (some (hs.set i .word,ch), some (hs,ch)) else none

private def received (i : Nat) : Effect Local Shared → Option (Effect Local Shared)
  | .wait => some .wait
  | .next false x g => some (.next false x g)
  | .next true (heap, loc) g => do
    let .word v ← loc.last | none
    return .next true (System.putWord heap i v, loc) g

def runtime (capacity : Nat) : Runtime Local Op Cut Event Shared where
  split := (baseRuntime capacity).split
  join := (baseRuntime capacity).join
  prim
    | .system op, x, g, e => (baseRuntime capacity).prim (.inl op) x g e
    | .channel op, x, g, e => (baseRuntime capacity).prim (.inr op) x g e
    | .sendWord block i, (heap,ch), g, e => do
      let word ← System.getWord? heap i
      (baseRuntime capacity).prim (.inr (.send block (.word word))) (heap,ch) g e
    | .recvWord block i, x, g, e =>
      ((baseRuntime capacity).prim (.inr (.recv block .word)) x g e).bind (received i)

private theorem checked_send {ch : Channel.Rights} (tx : ch.tx) (block : Bool) (v : UInt64) :
    (Channel.rules .word).prim (.send block (.word v)) ch = some (some ch,some ch) := by
  simp [Channel.rules, Protocol.Value.kind, tx]
  rfl

private theorem checked_recv {ch : Channel.Rights} (rx : ch.rx) (block : Bool) :
    (Channel.rules .word).prim (.recv block .word) ch = some (some ch,some ch) := by
  simp [Channel.rules, rx]
  rfl

/-- The bridge is verified from the actual register access and FIFO transitions.
    Successful receipt updates the type of the destination. Failure preserves
    its old type. Neither arm can replace an owned buffer with a word. -/
theorem laws (capacity : Nat) :
    Laws rules (runtime capacity) (model capacity) := by
  have heapLaw := System.laws
  have channel := Channel.laws Protocol.Kind.word capacity
  have base := Link.laws heapLaw channel
  refine ⟨base.widen, base.refl, base.stable, base.descend, base.left, base.right, ?_,
    base.partition, base.recombine⟩
  intro op ⟨t,ch⟩ outs ⟨d,f⟩ ⟨x,y⟩ ⟨g,w⟩ ⟨ev,io⟩ ok rep world
  cases op with
  | system op =>
    exact base.primitive (op := .inl op) (t := (t,ch)) (d := (d,f)) (x := (x,y))
      (g := (g,w)) (e := (ev,io)) ok rep world
  | channel op =>
    exact base.primitive (op := .inr op) (t := (t,ch)) (d := (d,f)) (x := (x,y))
      (g := (g,w)) (e := (ev,io)) ok rep world
  | sendWord block i =>
    simp only [rules] at ok
    split at ok <;> try contradiction
    rename_i valid
    obtain ⟨reg, tx⟩ := Bool.and_eq_true_iff.mp valid
    cases ok
    have sys : System.Rep d t x := rep.1
    obtain ⟨v, hv⟩ := sys.wordAt (beq_iff_eq.mp reg)
    rcases channel.primitive (e := io) (checked_send tx block v) rep.2 world.2 with
      wait | ⟨k,z,h,u,raw,arm, fit,wf,act⟩
    · exact Or.inl (by simp [runtime, hv, Link.right_effect, wait])
    · have ueq : ch = u := by cases k <;> simpa [pick] using arm
      subst u
      exact Or.inr ⟨k,(x,z),(g,h),(t,ch),
        by simp [runtime, hv, Link.right_effect, raw],
        by cases k <;> rfl, ⟨sys,fit⟩, ⟨world.1,wf⟩, ⟨heapLaw.refl d g,act⟩⟩
  | recvWord block i =>
    simp only [rules] at ok
    split at ok <;> try contradiction
    rename_i valid
    obtain ⟨reg, rx⟩ := Bool.and_eq_true_iff.mp valid
    cases ok
    have sys : System.Rep d t x := rep.1
    rcases channel.primitive (e := io) (checked_recv rx block) rep.2 world.2 with
      wait | ⟨k,z,h,u,raw,arm,fit,wf,act⟩
    · exact Or.inl (by simp [runtime, Link.right_effect, wait, received])
    · have ueq : ch = u := by cases k <;> simpa [pick] using arm
      subst u
      cases k with
      | false =>
        exact Or.inr ⟨false,(x,z),(g,h),(t,ch),
          by simp [runtime, Link.right_effect, raw, received],
          rfl, ⟨sys,fit⟩, ⟨world.1,wf⟩, ⟨heapLaw.refl d g,act⟩⟩
      | true =>
        obtain ⟨v, got⟩ := Channel.recv_word (cap := capacity) raw
        exact Or.inr ⟨true,(System.putWord x i v,z),(g,h),(t.set i .word,ch),
          by simp [runtime, Link.right_effect, raw, received, got],
          rfl, ⟨sys.setWord reg v,fit⟩, ⟨world.1,wf⟩, ⟨heapLaw.refl d g,act⟩⟩

abbrev Proc := Language.Proc Ctx Op Cut
abbrev Program := Language.Program Ctx Op Cut

private def args : System.Ctx := [.word, .owner, .word]
private def finished : Ctx := ([.word, .vacant, .word], {})
private def rightRows : System.Ctx := [.owner, .word]

private def main : Proc :=
  ⟨(args,.both), (finished,finished), [
    ((args,.both), .fork (1,.sender) 1 2 1 5),
    ((args,{}), .prim (.system (.set 2 (.lit 0))) 2 2),
    ((args,{}), .prim (.system (.load 2 1 (.lit 0))) 3 5),
    ((args,{}), .prim (.system (.release 1)) 4 4),
    (finished, .ret true),
    ((args,{}), .prim (.system (.release 1)) 6 6),
    (finished, .ret false)]⟩

private def sender : Proc :=
  let entry : Ctx := ([.word], .sender)
  let done : Ctx := ([.word], {})
  ⟨entry, (done,done), [
    (entry, .prim (.sendWord true 0) 1 3),
    (entry, .prim (.channel (.close .tx)) 2 2),
    (done, .ret true),
    (entry, .prim (.channel (.close .tx)) 4 4),
    (done, .ret false)]⟩

private def receiver (dst : Nat) : Proc :=
  let entry : Ctx := (rightRows,.receiver)
  let done : Ctx := (rightRows,{})
  ⟨entry, (done,done), [
    (entry, .prim (.recvWord true dst) 1 3),
    (entry, .prim (.system (.store 0 (.lit 0) (.reg 1))) 2 3),
    (entry, .prim (.channel (.close .rx)) 4 4),
    (entry, .prim (.channel (.close .rx)) 5 5),
    (done, .ret true),
    (done, .ret false)]⟩

/-- Send an arbitrary input register and store the received word in a heap
    buffer. The parent clears the scratch register, reloads the buffer into it,
    and releases the allocation. Both child procedures close their own end. -/
def relay : Program := [main, sender, receiver 1]

theorem checked : Language.check rules relay = true := by decide

/-- The receiver's slot zero owns the heap buffer. Assigning a received word
    into it would destroy the only owner. The entire program is rejected. -/
theorem rejects_overwrite : Language.check rules [main, sender, receiver 0] = false := by decide

private def wordRow (name : Nat) (v : UInt64) : System.Row := ⟨name, 0, .word v, [], []⟩
private def owner : System.Row := ⟨1, 1, .owner 0 #[0], [], []⟩
private def input (v : UInt64) : Local :=
  ([wordRow 0 v, owner, wordRow 2 0], {owned := .both})

private def start : Shared := ((), {})
private def territory : List Nat × Channel.Rights := ([0,1,2],.both)

private theorem initial (v : UInt64) : (model 1).rep territory main.entry (input v) start := by
  constructor
  · refine ⟨rfl, .refl _, by decide, ?_⟩
    intro r member
    simp [input] at member
    rcases member with rfl | rfl | rfl <;> exact List.Perm.refl _
  · exact ⟨rfl, fun _ ha => ha, fun _ _ => rfl, by simp [input]⟩

/-- Arbitrary finite schedules, including blocking receives, precommit I/O
    failures, and unfair schedules, preserve both libraries' invariants. -/
theorem all_schedules (v : UInt64) (turns : List (Turn Event)) :
    ∃ m g, run (runtime 1) (erase relay) (.active 0 0 (input v)) start turns = some (m,g) ∧
      Channel.Valid .word 1 g.2 ∧ ∀ b x, m.result? = some (b,x) →
        System.Rep territory.1 finished.1 x.1 ∧ Channel.Fits .word territory.2 {} x.2 g.2 := by
  obtain ⟨m,g,ran,_,world,exit⟩ := Language.checked_run (laws 1) checked
    (show relay[0]? = some main from rfl) (initial v)
    (show (model 1).world start from ⟨True.intro, Channel.initial_valid _ _⟩) turns
  refine ⟨m,g,ran,world.2,fun b x done => ?_⟩
  cases b <;> exact exit _ _ done

private def leftTurn : Turn Event := ⟨[true], true, (true,true)⟩
private def rightTurn : Turn Event := ⟨[false], true, (true,true)⟩

/-- Receiver first waits on the empty FIFO. It wakes after the sender commits. -/
def schedule : List (Turn Event) :=
  [leftTurn, rightTurn, leftTurn, rightTurn, leftTurn, rightTurn, leftTurn, rightTurn,
    rightTurn, leftTurn, leftTurn, leftTurn, leftTurn, leftTurn]

structure Observed where
  ok : Bool
  value : UInt64
  receipts : List Nat
  sent : List Protocol.Value
  delivered : List Protocol.Value
  pending : List Protocol.Value
  discarded : List Protocol.Value
  ends : Channel.Rights
  deriving Repr, DecidableEq

def observe (result : Option (Machine Local Cut × Shared)) : Option Observed := do
  let (m,(_,q)) ← result
  let (ok,(heap,_)) ← m.result?
  let cell ← heap[1]?
  return ⟨ok, ← System.getWord? heap 2, cell.receipts, q.sent, q.received, q.pending, q.discarded, q.ends⟩

set_option maxRecDepth 8000 in
theorem arbitrary_delivery (v : UInt64) :
    observe (run (runtime 1) (erase relay) (.active 0 0 (input v)) start schedule) =
      some ⟨true, v, [0], [.word v], [.word v], [], [], {}⟩ := by rfl

set_option maxRecDepth 8000 in
/-- A failed receive closes the consumer and discards the already enqueued
    packet. The parent still releases the buffer on its failure exit. -/
theorem receive_failure (v : UInt64) :
    let failure := [leftTurn, leftTurn, {rightTurn with env := (true,false)},
      leftTurn, rightTurn, leftTurn, rightTurn, leftTurn, leftTurn, leftTurn]
    observe (run (runtime 1) (erase relay) (.active 0 0 (input v)) start failure) =
      some ⟨false, 0, [0], [.word v], [], [], [.word v], {}⟩ := by rfl

private def overwritten (v : UInt64) : Option (UInt64 × Nat × List Nat) := do
  let .next true (rows,_) _ ← (runtime 1).prim (.recvWord true 0)
    ([owner], {owned := .receiver}) ((), ({} : Channel.Queue).push (.word v)) (true,true) | none
  let r ← rows[0]?
  return (← System.getWord? rows 0, r.next, r.receipts)

/-- The unchecked receive obtains the word and silently drops the buffer.
    The bank issued one identity and has zero receipts after replacement. -/
theorem raw_loses_owner (v : UInt64) : overwritten v = some (v,1,[]) := rfl

end Colang.LinkProgram
