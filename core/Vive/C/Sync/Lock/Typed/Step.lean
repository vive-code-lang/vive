-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Host

/-! A checked interaction of the typed client and the following private instruction segment. Array actions execute the actual instruction. Mutex packets resolve at a prepared native call and resume with the actual host reply. The assertions relate the exact host and reference memory at each endpoint. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

abbrev Permit := Nat → Activation → Bool
abbrev Options := Segments.Options
abbrev Thread := Scheduler.Task

def At (x : Sample cfg b) (v : Head p) (t : Thread) (w : World) (s : State) :=
  v.at (env (x.withMem s.mem)) t ∧ w.memory = s.mem

def Precise (cfg : Config) (b : Bool) (start : Head p) (cmd : Message Term) (end_ : Head p) (n : Nat) :=
  ∀ (x : Sample cfg b) {text : String} (lib : Installed text) (e : Services) (options : Options) (admit : Permit)
    (clk : Clock) (i : Nat) {s last : State} {t : Thread} {w : World},
    At x start t w s → Serves lib e x.policy s (cmd.map x.eval) last →
    ∃ next v, Hosted.run (driver lib e) p options x.policy t (w,s.host) (span clk i n) admit = .ok (next,v,last.host) ∧
      At x end_ next v last

structure Edge (cfg : Config) (b : Bool) (v : Head p) (event : Message Term) where
  next : Head p
  length : Nat
  proof : Precise cfg b v event next length

private theorem localStep {cur : Cursor p} {event : Local Term} (one : EffectAt cfg b op cur.current.slots event)
    (site : cur.code = some (.step op y n)) 
    (segment : Segments.Segment (env (c := cfg) (b := b)) (cur.goto (if one.ok then y else n) one.out)) :
    Precise cfg b (.active cur) (.local_ event) segment.head (segment.length+1) := by
  intro x text lib e opt admit clk i s last t w at_ step_
  obtain ⟨⟨a,rfl,own⟩,mem⟩ := at_
  let z := x.withMem s.mem
  obtain ⟨allowed,rfl⟩ := step_
  change (event.map z.eval).permitted z.policy z.mem at allowed
  rw [event.allowed_map] at allowed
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
  · change At x _ _ _ ⟨(event.map z.eval).after_ z.policy z.mem,s.host⟩
    rw [event.after_map]
    exact ⟨done_,m⟩

def localEdge {cur : Cursor p} {event : Local Term} (one : EffectAt cfg b op cur.current.slots event)
    (site : cur.code = some (.step op y n)) : Edge cfg b (.active cur) (.local_ event) :=
  let next_ := cur.goto (if one.ok then y else n) one.out
  let segment := Segments.walk (reader cfg b p) next_
  ⟨segment.head,segment.length+1,localStep one site segment⟩

def remote {top : Head p} {q : Packet Term}
    (z : Segments.Pointed (env (c := cfg) (b := b)) top q.question) : Edge cfg b top (.raw q) :=
  ⟨z.next.head,z.next.length+1,by
    intro x text lib e opt admit clk i s last t w at_ step_
    obtain ⟨mem,one⟩ := step_
    let point := x.withMem s.mem
    have reply_ := Issued.provides (x := point) one
    obtain ⟨u,v,tick,after_,node⟩ := z.runs (cfg := opt) (admit := admit) reply_ at_.1 at_.2 clk i
    refine ⟨u,v,tick,?_⟩
    unfold At; rw [mem]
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
