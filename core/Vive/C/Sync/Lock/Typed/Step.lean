-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Host

/-! A checked interaction of the typed client and the following private instruction segment. Array actions execute the actual instruction. Mutex packets resolve at a prepared native call and resume with the actual host reply. The assertions relate the exact host and reference memory at each endpoint. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Scheduler (Activation)
variable {cfg : Config} {b : Bool} {p : Core.Checked}

abbrev Permit := Nat → Activation → Bool
abbrev Options := Segments.Options
abbrev Thread := Scheduler.Task

def protocol (cfg : Config) (b : Bool) : Trace.Protocol (Sample cfg b) Term Obj (Message Term) (Message UInt64) :=
  ⟨(·.policy),fun x m => env (x.withMem m),fun x => Message.map x.eval,fun lib e x => Serves lib e x.policy⟩

abbrev At (x : Sample cfg b) := Trace.At (protocol cfg b) (p := p) x
abbrev Edge (cfg : Config) (b : Bool) := Trace.Edge (protocol cfg b) (p := p)

def localEdge {cur : Cursor p} {event : Local Term} (one : EffectAt cfg b op cur.current.slots event)
    (site : cur.code = some (.step op y n)) : Edge cfg b (.active cur) (.local_ event) :=
  let next_ := cur.goto (if one.ok then y else n) one.out
  let segment := Segments.walk (reader cfg b p) next_
  ⟨segment.head,segment.length+1,by
    intro x text lib e opt admit clk i s last t w at_ step_
    let z := x.withMem s.mem
    obtain ⟨allowed,rfl⟩ := step_
    change (event.map z.eval).permitted z.policy z.mem at allowed
    rw [event.allowed_map] at allowed
    have eq : (event.map x.eval).after_ x.policy s.mem = event.memory z := event.after_map (x := z)
    rw [eq]
    exact segment.afterLocal (x := z) (y := z.withMem (event.memory z)) site one.simple
      (by rw [at_.2]; exact one.exact_ z allowed) (funext (cells z)) at_.1 clk i⟩

def remote {top : Head p} {q : Packet Term}
    (z : Segments.Pointed (env (c := cfg) (b := b)) top q.question) : Edge cfg b top (.raw q) :=
  ⟨z.next.head,z.next.length+1,by
    intro x text lib e opt admit clk i s last t w at_ step_
    obtain ⟨mem,one⟩ := step_
    let point := x.withMem s.mem
    have reply_ := Issued.provides (x := point) one
    obtain ⟨u,v,tick,after_,node⟩ := z.runs (cfg := opt) (admit := admit) reply_ at_.1 at_.2 clk i
    refine ⟨u,v,tick,?_⟩
    unfold Trace.At; rw [mem]
    exact ⟨node,after_⟩⟩

def edge (c : Config) (b : Bool) (head : Head p) (msg : Message Term) : Option (Edge c b head msg) :=
  match msg with
  | .raw packet => (Segments.post (reader c b p) head packet.question).map remote
  | .local_ event => match head with
    | .active cur => match site : cur.code with
      | some (.step op _ _) => (effect? c b op cur.current.slots event).map (localEdge · site)
      | _ => none
    | _ => none

end Vive.C.Sync.Lock.Typed
