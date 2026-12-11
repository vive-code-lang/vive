-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Syntax

/-! Raw stores, reads and publication tickets. A selected acquire load
imports the release frontier recorded at that modification index. -/

namespace Vive.Publish

open Vive.Memory (Loan)

inductive StoreOrder where | relaxed | release
inductive LoadOrder where | relaxed | acquire

structure Message (bits : Nat) where
  word : BitVec bits
  releaseFront : Option Nat
  deriving Repr, DecidableEq

structure Raw (bits : Nat) where
  payloads : Array Nat
  flag : Array (Message bits)

structure Reader where
  flagFront : Nat := 0
  payloadFront : Nat := 0
  deriving Repr, DecidableEq

def Raw.empty (bits : Nat) : Raw bits := ⟨#[], #[⟨0, none⟩]⟩

def Raw.write (m : Raw bits) (v : Nat) : Raw bits :=
  {m with payloads := m.payloads.push v}

def Raw.store (m : Raw bits) (order : StoreOrder) (word : BitVec bits) : Raw bits :=
  let front := match order with | .relaxed => none | .release => some m.payloads.size
  {m with flag := m.flag.push ⟨word, front⟩}

/-- The scheduler chooses `rf`. The program observes only the loaded word. -/
def Raw.load (m : Raw bits) (order : LoadOrder) (r : Reader) (rf : Nat) :
    Option (BitVec bits × Reader) :=
  if r.flagFront ≤ rf then m.flag[rf]?.map fun msg =>
    let front := match order with
      | .relaxed => r.payloadFront
      | .acquire => max r.payloadFront (msg.releaseFront.getD 0)
    (msg.word, ⟨rf, front⟩)
  else none

inductive Fault where | missing | dataRace
  deriving Repr, DecidableEq

def Raw.plainRead (m : Raw bits) (r : Reader) (slot : Nat) : Except Fault Nat :=
  match m.payloads[slot]? with
  | none => .error .missing
  | some v => if slot < r.payloadFront then .ok v else .error .dataRace

/-- Litmus observation when the payload itself is atomic. The first load of this
cell may select its initial zero only if it has no ordered producer write. -/
inductive PayloadSource where | initial | written

def Raw.firstAtomicRead (m : Raw bits) (r : Reader) (slot : Nat) : PayloadSource → Option Nat
  | .initial => if r.payloadFront ≤ slot then some 0 else none
  | .written => m.payloads[slot]?

structure Ticket (bits : Nat) where
  slot : Nat
  fitsWord : slot + 1 < 2^bits

def Ticket.word (t : Ticket bits) := BitVec.ofNat bits (t.slot + 1)
def Ticket.loan (t : Ticket bits) : Loan := ⟨⟨0, t.slot, 1⟩, .read⟩

/-- The ticket may be known to the reader before publication. The slot bound prevents
wrap. On tag-space exhaustion this instance accepts no further publications. -/
def publish? (m : Raw bits) (v : Nat) : Option (Ticket bits × Raw bits) :=
  if h : m.payloads.size + 1 < 2^bits then
    let t : Ticket bits := ⟨m.payloads.size, h⟩
    some (t, (m.write v).store .release t.word)
  else none

/-- Erased polling needs one acquire load and one equality check. The source event
index, message history, and reader frontiers are semantic machinery. -/
def poll (m : Raw bits) (r : Reader) (t : Ticket bits) (rf : Nat) : Option (Reader × Option Loan) :=
  (m.load .acquire r rf).map fun (word, next) =>
    (next, if word = t.word then some t.loan else none)

end Vive.Publish
