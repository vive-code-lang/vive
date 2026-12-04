-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Programs
import Vive.C.Service.Runtime.Execute

/-!
# Atomic FIFO transitions

The full bit selects the one pending word. A closed receiver refuses
a send. Closing the transmitter preserves its pending word for a
final successful receive. Only a successful receive updates the
thread's last word or the supplied output address.
-/
namespace Vive.C.Service.Runtime

namespace Channel

attribute [local simp] Program.run Program.waiting Program.reply Code.run Update.run Expr.eval
  Programs.on Programs.off Programs.get Programs.notify Programs.set Programs.seq
  Field.get Atom.truth Field.assign Field.bump

def open_ (f : Frame) : Result Outcome :=
  .ok (.returned none {f with queue := {f.queue with tx := f.args.tx,rx := f.args.rx}})

def send (observe : Bool) (f : Frame) : Result Outcome := do
  let q := f.queue
  if f.args.blocking && f.args.io && q.rx && q.full then return .waiting
  let ok := q.rx && f.args.io && !q.full
  let seen := {f.local_ with closed := !q.rx}
  let next := {f with ok,local_ := seen}
  if !ok then return .returned (some false) next
  let journal ← if observe then q.journal.record f.args.alloc f.args.word else .ok q.journal
  let next := {next with queue := {q with full := true,pending := f.args.word,journal}}
  return .returned (some true) (next.wake .channel true)

def recv (observe : Bool) (f : Frame) : Result Outcome :=
  let q := f.queue
  if f.args.blocking && f.args.io && q.tx && !q.full then .ok .waiting
  else
    let ok := f.args.io && q.full
    let seen := {f.local_ with closed := f.args.io && !q.full && !q.tx}
    let next := {f with ok,local_ := seen}
    if !ok then .ok (.returned (some false) next)
    else
      let received := if observe then (q.received+1)%2^64 else q.received
      let output := if f.args.output then some q.pending else f.output
      let after := {next with queue := {q with full := false,received},local_ := {seen with hasLast := true,last := q.pending},output}
      .ok (.returned (some true) (after.wake .channel true))

def close (f : Frame) : Result Outcome :=
  let q := if f.args.tx then {f.queue with tx := false} else {f.queue with rx := false,full := false}
  let next := {f with queue := q,local_ := {f.local_ with closed := false}}
  .ok (.returned none (next.wake .channel true))

def closed (f : Frame) : Result Outcome := .ok (.returned (some f.local_.closed) f)
def matches_ (f : Frame) : Result Outcome :=
  .ok (.returned (some (f.local_.hasLast && f.local_.last == f.args.word)) f)

theorem init_eq : Programs.init.run f = open_ f := rfl

theorem send_eq : (Programs.send observe).run f = send observe f := by
  rcases f with ⟨⟨block,io,word,decimal,out,s,r,alloc⟩,⟨tx,rx,full,pending,journal,received⟩,obs,pub,a,b,value,wakes⟩
  cases observe <;> cases block <;> cases io <;> cases rx <;> cases full <;> try rfl
  all_goals cases h : journal.record alloc word <;>
    simp [send,Programs.send,bind,Except.bind,pure,Except.pure,Except.map,h,Frame.wake]

theorem recv_eq : (Programs.recv observe).run f = recv observe f := by
  rcases f with ⟨⟨block,io,word,decimal,out,s,r,alloc⟩,⟨tx,rx,full,pending,journal,received⟩,obs,pub,a,b,value,wakes⟩
  cases observe <;> cases block <;> cases io <;> cases tx <;> cases full <;> cases out <;> rfl

theorem close_eq : Programs.close.run f = close f := by
  rcases f with ⟨⟨block,io,word,decimal,out,s,r,alloc⟩,q,obs,pub,a,b,value,wakes⟩
  cases s <;> rfl

theorem closed_eq : Programs.closed.run f = closed f := rfl
theorem matches_eq : Programs.matches_.run f = matches_ f := rfl

end Channel

end Vive.C.Service.Runtime
