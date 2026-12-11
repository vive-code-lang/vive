-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Globals
import Vive.C.Service.Runtime.Channel
import Vive.C.Service.Runtime.Bridge.Setup

/-!
# The physical FIFO behind a generated worker

The allocation starts at eight words and doubles when a send
fills the previous allocation. The stale cell in an empty queue
contains the last word sent. Projection to the ordinary build
removes the receipt vector and its consumption count.
-/
namespace Vive.C.Service.Body.Scheduling.Messages

open Runtime (Queue)

def capacity : Nat → Nat
  | 0 => 0
  | n+1 =>
    let prev := capacity n
    if prev > n then prev else Runtime.Growth.standard.next prev

def physical (g : Globals) : Queue :=
  let f := g.libs.fifo
  ⟨g.tx,f.rx,g.pending.isSome,g.pending.getD (f.sent.getLast?.getD 0),⟨f.sent,capacity f.sent.length⟩,f.received⟩

def view (w : World) := physical (globals w)

/-- The worker stores exactly the information needed to reconstruct
    the physical queue, including its stale word and journal capacity. -/
theorem view_eq : view w = view z ↔ w.tx = z.tx ∧ w.pending = z.pending ∧ w.libraries.fifo = z.libraries.fifo := by
  constructor
  · intro eq
    have pending := congrArg (fun q : Queue => if q.full then some q.pending else none) eq
    refine ⟨congrArg Queue.tx eq,?_,congrArg (fun q : Queue => FIFO.mk q.journal.sent q.received q.rx) eq⟩
    cases left : w.pending <;> cases right : z.pending <;>
      simp [view,physical,globals,left,right] at pending ⊢ <;> assumption
  · rintro ⟨tx,pending,fifo⟩
    simp only [view,physical,globals,tx,pending,fifo]

def initial (input : Inputs) : Queue :=
  let (tx,rx) := input.channel.getD (false,false)
  {tx,rx}

theorem start {defs : Definitions} (init : defs.start input = some a) : view a.world = initial input :=
  congrArg physical (Globals.entry init)

def local_ (seen : Body.Local) : Runtime.Local := ⟨seen.peerClosed,seen.last.isSome,seen.last.getD 0⟩

def erase (q : Queue) : Queue := {q with journal := {},received := 0}

def project (mode : Bool) (q : Queue) : Queue := if mode then q else erase q

def frame (mode : Bool) (w : World) (seen : Body.Local) (args : Runtime.Args) : Runtime.Frame :=
  {queue := project mode (view w),local_ := local_ seen,args}

def setupHeader (files : Runtime.Files) (mode : Bool) (input : Inputs) : Option Queue := do
  let some (tx,rx) := input.channel | return {}
  let .ok (.returned none f) ← Runtime.invoke files mode .init {args := {tx,rx}} | none
  return f.queue

theorem initialized (h : Runtime.Certificate files mode) (input : Inputs) :
    setupHeader files mode input = some (project mode (initial input)) := by
  unfold setupHeader initial
  cases input.channel with
  | none => cases mode <;> rfl
  | some ends =>
    rcases ends with ⟨tx,rx⟩
    simp only [h.invoked,Runtime.transition,Runtime.Channel.open_]
    cases mode <;> rfl

end Vive.C.Service.Body.Scheduling.Messages
