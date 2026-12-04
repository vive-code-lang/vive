-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Local
import Vive.C.Sync.Carried.Typed.Packet

/-! Execute a local element operation or an external provider call through the actual hosted scheduler, then complete the checked private segment that follows. The symbolic endpoint remains valid at the resulting reservation ledger. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {s : Scenario} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
abbrev Services := Runtime.Choices
abbrev Options := Segments.Options

structure State where
  mem : Memory
  host : Host

def Serves (lib : Installed text) (e : Services) (x : Sample) (s : State) (event : Call) (t : State) :=
  match event with
  | .local_ a => Local.permitted x.policy s.mem a ∧ t = {s with mem := Local.after_ x.policy s.mem a}
  | .raw r ok => t.mem = s.mem ∧ Received x r ok lib e s.host t.host

inductive Stream (lib : Installed text) (e : Services) (x : Sample) : State → List Call → State → Prop
  | nil : Stream lib e x a [] a
  | cons (event : Serves lib e x a msg mid) (tail : Stream lib e x mid xs last) :
      Stream lib e x a (msg::xs) last

variable {op : Core.Op}

def At (x : Sample) (v : Head p) (t : Thread) (w : World) (s : State) :=
  v.at (world (x.withMem s.mem)) t ∧ w.memory = s.mem

def Precise (start : Head p) (cmd : Call) (end_ : Head p) (n : Nat) :=
  ∀ (x : Sample) {text : String} (lib : Installed text) (e : Services) (options : Options) (admit : Permit)
    (clk : Clock) (i : Nat) {s last : State} {t : Thread} {w : World},
    At x start t w s → Serves lib e x s cmd last →
    ∃ next v, Hosted.run (driver lib e) p options x.policy t (w,s.host) (span clk i n) admit = .ok (next,v,last.host) ∧
      At x end_ next v last

structure Edge (v : Head p) (event : Call) where
  next : Head p
  length : Nat
  proof : Precise v event next length

private theorem localStep {cur : Cursor p} {event : Local} (one : EffectAt op cur.current.slots event)
    (site : cur.code = some (.step op y n)) 
    (segment : Segments.Segment (world) (cur.goto (if one.ok then y else n) one.out)) :
    Precise (.active cur) (.local_ event) segment.head (segment.length+1) := by
  intro x text lib e opt admit clk i s last t w at_ step_
  obtain ⟨⟨a,rfl,own⟩,mem⟩ := at_
  let z := x.withMem s.mem
  obtain ⟨allowed,rfl⟩ := step_
  obtain ⟨a',turn,ready⟩ := one.turn (x := z) (options := opt) (drv := driver lib e)
    (permit := admit (clk i)) (h := s.host) site mem own allowed
  let out := z.withMem (event.memory z)
  let v := {w with memory := event.memory z}
  have tail := segment.sound out a' ready
  obtain ⟨next,final_,ran,m,done_⟩ := Segments.Delay.until (d := driver lib e) (cfg := opt) (h := s.host)
    (admit := admit) (w := v) tail rfl clk (i+1)
  refine ⟨next,final_,?_,?_⟩
  · change Hosted.select (driver lib e) p opt x.policy _ _ _ = _ at turn
    simp only [Segments.span_more,Hosted.run,Hosted.step,Scheduler.visit,turn,bind,Except.bind]
    exact ran
  · exact ⟨done_,m⟩

def localEdge {cur : Cursor p} {event : Local} (one : EffectAt op cur.current.slots event)
    (site : cur.code = some (.step op y n)) : Edge (.active cur) (.local_ event) :=
  let next_ := cur.goto (if one.ok then y else n) one.out
  let segment := Segments.walk (scan p) next_
  ⟨segment.head,segment.length+1,localStep one site segment⟩

def remote {top : Head p} {r : Role} {ok : Bool}
    (z : Segments.Pointed (world) top (question r ok)) : Edge top (.raw r ok) :=
  ⟨z.next.head,z.next.length+1,by
    intro x text lib e opt admit clk i s last t w at_ step_
    obtain ⟨mem,one⟩ := step_
    have reply_ := one.answers s.mem
    obtain ⟨u,v,tick,after_,node⟩ := z.runs (cfg := opt) (admit := admit) reply_ at_.1 at_.2 clk i
    refine ⟨u,v,tick,?_⟩
    unfold At; rw [mem]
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
