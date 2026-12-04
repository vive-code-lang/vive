-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.State

/-!
# Executing a parsed critical section

The wait condition is evaluated while the lock is held. A waiting
attempt releases the lock with no updates and will test the condition
again on reacquisition. A completed attempt has the effects of the
ordered C assignments and notifications.
-/
namespace Vive.C.Service.Runtime

def Field.assign (f : Frame) : Field → Atom → Result Frame
  | .ok,v => .ok {f with ok := v.truth}
  | .room,v => .ok {f with room := v.truth}
  | .peerClosed,v => .ok {f with local_ := {f.local_ with closed := v.truth}}
  | .hasLast,v => .ok {f with local_ := {f.local_ with hasLast := v.truth}}
  | .last,.word v => .ok {f with local_ := {f.local_ with last := v}}
  | .tx,v => .ok {f with queue := {f.queue with tx := v.truth}}
  | .rx,v => .ok {f with queue := {f.queue with rx := v.truth}}
  | .full,v => .ok {f with queue := {f.queue with full := v.truth}}
  | .pending,.word v => .ok {f with queue := {f.queue with pending := v}}
  | .first,.decimal p => .ok {f with publication := {f.publication with first := p}}
  | .observed,.decimal p => .ok {f with publication := {f.publication with observed := p}}
  | .output,.word v => if f.args.output then .ok {f with output := some v} else .error .undefined
  | _,_ => .error .undefined

def Field.bump (f : Frame) : Field → Result Frame
  | .count => .ok {f with publication := {f.publication with count := (f.publication.count+1)%2^32}}
  | .received => .ok {f with queue := {f.queue with received := (f.queue.received+1)%2^64}}
  | _ => .error .undefined

def Frame.wake (f : Frame) (lock : Monitor) (all : Bool) :=
  {f with wakes := f.wakes ++ [Wake.mk lock all]}

def Update.run (f : Frame) : Update → Result Frame
  | .assign dst src | .let_ dst src => dst.assign f (src.eval f)
  | .bump dst => dst.bump f
  | .record e => do
    let .word v := e.eval f | throw .undefined
    let journal ← f.queue.journal.record f.args.alloc v
    return {f with queue := {f.queue with journal}}
  | .signal which all => .ok (f.wake which all)

def Code.run (f : Frame) : Code → Result Frame
  | .end_ => .ok f
  | .put op more => op.run f >>= more.run
  | .choose cond yes no => if (cond.eval f).truth then yes.run f else no.run f

inductive Outcome where
  | waiting
  | returned (value : Option Bool) (frame : Frame)
  deriving DecidableEq, Repr

def Program.waiting (p : Program) (f : Frame) := p.condition.any (fun e => (e.eval f).truth)

def Program.reply (p : Program) (f : Frame) := p.result.map (fun e => (e.eval f).truth)

def Program.run (p : Program) (f : Frame) : Result Outcome :=
  if p.waiting f then .ok .waiting
  else (p.body.run f).map fun z => .returned (p.reply z) z

end Vive.C.Service.Runtime
