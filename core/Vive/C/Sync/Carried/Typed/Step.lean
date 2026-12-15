-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Trace
import Vive.C.Sync.Carried.Typed.Local
import Vive.C.Sync.Carried.Typed.Packet

/-! Execute a local element operation or an external provider call through the actual hosted scheduler, then complete the checked private segment that follows. The symbolic endpoint remains valid at the resulting reservation ledger. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library.SharedCell (world)
open Runtime (Installed)
variable {p : Core.Checked}

abbrev Services := Runtime.Choices
abbrev Options := Segments.Options

abbrev State := Trace.State

def Serves (lib : Installed text) (e : Services) (x : Sample) (s : State) (event : Call) (t : State) :=
  match event with
  | .local_ a => Local.permitted x.policy s.mem a ∧ t = {s with mem := Local.after_ x.policy s.mem a}
  | .raw r ok => t.mem = s.mem ∧ Received x r ok lib e s.host t.host

abbrev Stream (lib : Installed text) (e : Services) (x : Sample) := Trace.Stream (Serves lib e x)

def protocol : Trace.Protocol Sample Unit Obj Call Call :=
  ⟨(·.policy),fun x m => world (x.withMem m),fun _ => id,Serves⟩

abbrev At (x : Sample) := Trace.At protocol (p := p) x
abbrev Edge := Trace.Edge protocol (p := p)

def localEdge {op : Core.Op} {cur : Cursor p} {event : Local} (one : EffectAt op cur.current.slots event)
    (site : cur.code = some (.step op y n)) : Edge (.active cur) (.local_ event) :=
  let next_ := cur.goto (if one.ok then y else n) one.out
  let segment := Segments.walk (scan p) next_
  ⟨segment.head,segment.length+1,by
    intro x text lib e opt admit clk i s last t w at_ step_
    let z := x.withMem s.mem
    obtain ⟨allowed,rfl⟩ := step_
    exact segment.afterLocal (x := z) (y := z.withMem (event.memory z)) site one.simple
      (by rw [at_.2]; exact one.exact_ z allowed) (funext cells) at_.1 clk i⟩

def remote {top : Head p} {r : Role} {ok : Bool}
    (z : Segments.Pointed (world) top (question r ok)) : Edge top (.raw r ok) :=
  ⟨z.next.head,z.next.length+1,by
    intro x text lib e opt admit clk i s last t w at_ step_
    obtain ⟨mem,one⟩ := step_
    have reply_ := one.answers s.mem
    obtain ⟨u,v,tick,after_,node⟩ := z.runs (cfg := opt) (admit := admit) reply_ at_.1 at_.2 clk i
    refine ⟨u,v,tick,?_⟩
    unfold Trace.At; rw [mem]
    exact ⟨node,after_⟩⟩

def edge (head : Head p) (msg : Call) : Option (Edge head msg) :=
  match msg with
  | .raw r b => (Segments.post (scan p) head (question r b)).map remote
  | .local_ event => match head with
    | .active cur => match site : cur.code with
      | some (.step op _ _) => (effect? op cur.current.slots event).map (localEdge · site)
      | _ => none
    | _ => none

end Vive.C.Sync.Carried.Typed
