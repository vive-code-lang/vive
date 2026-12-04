-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Messages.Snapshot
import Vive.C.Service.Body.Scheduling.Statements
import Vive.C.Service.Runtime.Mutex.Realization

/-!
# FIFO invocations of a selected C statement

Record the actual evaluated arguments, worker address, destination
and continuation labels. Read a blocked request from its frozen
transfer. Its next attempt uses the same operand value.
-/
namespace Vive.C.Service.Body.Scheduling.Messages

open Runtime (Method)
open Runtime.Mutex (Event)

structure Call where
  method : Method
  args : Runtime.Args := {}
  dst : Option Nat := none
  labels : Option (String × String) := none
  deriving DecidableEq

structure Site where
  call : Call
  word : Option Scalar.Expr := none

def request : Request → Option Site
  | .send wait x => some ⟨{method := .send,args := {blocking := wait}},some x⟩
  | .receive wait dst => some {call := {method := .recv,args := {blocking := wait,output := dst.isSome},dst}}
  | .closed => some {call := {method := .closed}}
  | .last x => some ⟨{method := .matches_},some x⟩
  | _ => none

def atSite : Statement → Option Site
  | .inl (.close tx) => some {call := {method := .close,args := {tx}}}
  | .inr (.test op y n) => (request op).map fun s => {s with call := {s.call with labels := some (y,n)}}
  | _ => none

def uses (defs : Definitions) := defs.any fun fn =>
  fn.proc.blocks.any fun b =>
    (atSite (.inr b.2.last)).isSome || b.2.before.any (fun p => (atSite (.inl p)).isSome)

def current : Option Task → Option Thread
  | some (.active t _) | some (.part t _) | some (.blocked t ..) => some t
  | _ => none

def number : Path → Nat
  | [] => 1
  | right::rest => 2*number rest + if right then 1 else 0

def Site.bind (p : Site) (t : Thread) (w : World) (io : Bool) : Option Call := do
  let value ← match p.word with
    | none => some 0
    | some e => eval t.frame w e
  return {p.call with args := {p.call.args with word := value,io}}

def issue (mode : Bool) (s : State) (path : Path) (io : Bool) : Option (Call × Event) := do
  let leaf := s.1.locate path
  let site ← (statement leaf).bind atSite
  let t ← current leaf
  let c ← site.bind t s.2 io
  let f := frame mode s.2 t.seen c.args
  let act := Runtime.Mutex.Call.mk (number path) c.method (Runtime.Programs.expected mode c.method) f
  return (c,⟨act,Runtime.transition mode c.method f⟩)

def locked (e : Event) := e.call.code.mutex == some .channel

def markAt (mode : Bool) (s : State) (path : Path) (io : Bool) :=
  ((issue mode s path io).map Prod.snd).filter locked

def mark (mode io : Bool) (s : State) (tick : Nat) := markAt mode s (s.1.route tick) io

theorem issued (h : Runtime.Certificate files mode) (hit : issue mode s path io = some (op,e)) :
    Runtime.program files mode e.call.method = some e.call.code ∧
    Runtime.invoke files mode e.call.method e.call.input = some e.answer ∧
    e.before .channel = project mode (view s.2) := by
  unfold issue at hit
  obtain ⟨site,_,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨t,_,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨call,_,hit⟩ := Option.bind_eq_some.mp hit
  cases Option.some.inj hit
  exact ⟨h.program _,h.invoked _ _,rfl⟩

theorem parsed (h : Runtime.Certificate files mode) (hit : markAt mode s path io = some e) :
    e.valid files mode .channel ∧ e.before .channel = project mode (view s.2) := by
  unfold markAt at hit
  cases seen : issue mode s path io with
  | none => simp [seen] at hit
  | some v =>
    rcases v with ⟨call,ev⟩
    by_cases guard_ : locked ev
    · simp [seen,guard_,Option.filter] at hit
      cases hit
      obtain ⟨code,run,before⟩ := issued h seen
      exact ⟨⟨⟨code,eq_of_beq guard_⟩,run⟩,before⟩
    · simp [seen,guard_,Option.filter] at hit

end Vive.C.Service.Body.Scheduling.Messages
