-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Plan
import Vive.C.Sync.Source.Opening
import Vive.Core.Reference.Interleaving.Execution

/-! A returned execution includes the actual source task, its status and staged word, the original reference memory and the full sequence of provider responses. Prefixes compose across the parent’s preparation, the paired work and the caller continuation. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (Clock span)
open Scheduler (Activation World)
open Runtime (Installed Choices State driver)
open Native (Recipe Keys notes)
open Scheduled (Note)
abbrev Permit := Nat → Activation → Bool
variable {p : Core.Checked} {lib : Installed text} {e : Choices} {cfg : Segments.Options} {x : Input}
  {w : World} {h k : State} {c : Cursor p} {q : Ref p}

def startAt (q : Ref p) (banks : Array System.Row) := Execution.start q.body #[none] banks

theorem Plan.begins (pl : Plan q config seed) (x : Input) (banks : Array System.Row) :
    ∃ a, startAt q banks = .active a ∧ (root q).at (env x) a := by
  unfold startAt Execution.start
  rw [Entry.ungranted _ pl.ungranted]
  exact ⟨_,rfl,Segments.Cursor.begins (args := #[.vacant]) pl.vacant (env x)⟩

def Delivered (lib : Installed text) (e : Choices) (p : Core.Checked) (cfg : Segments.Options) (policy : Core.RunPolicy)
    (t : Scheduler.Task) (w : World) (h : State) (ticks : List Nat) (admit : Permit)
    (success : Bool) (outputs : Slots → Prop) (log : List Note) (table : Atomic.Heap) :=
  ∃ slots banks world last, Hosted.run (driver lib e) p cfg policy t (w,h) ticks admit =
      .ok (.returned (.returned success slots) noGrants banks,world,last) ∧
    world.memory = w.memory ∧ outputs slots ∧ Events lib e h log last ∧ last.words = table

theorem Delivered.prepend (path : Hosted.run (driver lib e) p cfg policy t (w,h) xs admit = .ok (u,v,k))
    (mem : v.memory = w.memory) (pre : Events lib e h items k)
    (answer : Delivered lib e p cfg policy u v k ys admit success outputs log table) :
    Delivered lib e p cfg policy t w h (xs++ys) admit success outputs (items++log) table := by
  obtain ⟨s,b,world,last,got,m,val,hist,end_⟩ := answer
  exact ⟨s,b,world,last,Segments.followed path got,m.trans mem,val,pre.append hist,end_⟩

theorem Delivered.step (path : Hosted.step (driver lib e) p cfg policy i (w,h) t (admit i) = .ok (u,v,h))
    (mem : v.memory = w.memory) (answer : Delivered lib e p cfg policy u v h ys admit success outputs log table) :
    Delivered lib e p cfg policy t w h (i::ys) admit success outputs log table := by
  have pre : Hosted.run (driver lib e) p cfg policy t (w,h) [i] admit = .ok (u,v,h) := by simp [Hosted.run,path,bind,Except.bind]
  exact answer.prepend pre mem .nil

abbrev Receipt (lib : Installed text) (e : Choices) (p : Core.Checked) (cfg : Segments.Options) (policy : Core.RunPolicy)
    (t : Scheduler.Task) (w : World) (h : State) (ticks : List Nat) (admit : Permit)
    (result : Option UInt64) (log : List Note) (table : Atomic.Heap) :=
  Delivered lib e p cfg policy t w h ticks admit result.isSome (fun slots => slots[0]? = some (result.map Value.word)) log table

theorem Receipt.prepend (path : Hosted.run (driver lib e) p cfg policy t (w,h) xs admit = .ok (u,v,k))
    (mem : v.memory = w.memory) (pre : Events lib e h items k)
    (answer : Receipt lib e p cfg policy u v k ys admit out log table) :
    Receipt lib e p cfg policy t w h (xs++ys) admit out (items++log) table := Delivered.prepend path mem pre answer

theorem Receipt.step (path : Hosted.step (driver lib e) p cfg policy i (w,h) t (admit i) = .ok (u,v,h))
    (mem : v.memory = w.memory) (answer : Receipt lib e p cfg policy u v h ys admit out log table) :
    Receipt lib e p cfg policy t w h (i::ys) admit out log table := Delivered.step path mem answer

private theorem output {head : Head p} (tag : published val head) (seen : head.at (env x) t) :
    ∃ slots banks, t = Scheduler.Task.returned (.returned val.isSome slots) noGrants banks ∧
      slots[0]? = some (val.map Value.word) := by
  cases head with
  | active _ => contradiction
  | returned ok cells =>
    obtain ⟨rfl,slot⟩ := of_decide_eq_true tag
    obtain ⟨bank,eq⟩ := seen
    refine ⟨(env x).slots cells,bank,eq,?_⟩
    simp only [Library.Adapter.Env.slots,Array.getElem?_map,slot,Option.map_some]
    cases val <;> rfl

theorem Answer.ret (path : Answer c rs val) (cur : c.at (env x) a) (mem : w.memory = x.memory)
    (hist : Events lib e h (notes x.keys rs) k) (end_ : k.words = table) (clk : Clock) (i : Nat) :
    Receipt lib e p cfg x.policy (.active a) w h (span clk i path.route.length) admit val (notes x.keys rs) table := by
  obtain ⟨u,v,run,m,last⟩ := path.route.runs (cfg := cfg) (admit := admit) hist.supplies cur mem clk i
  obtain ⟨slots,banks,rfl,out⟩ := output path.ends last
  exact ⟨slots,banks,v,k,run,m.trans mem.symm,out,hist,end_⟩

def ResultAt (lib : Installed text) (e : Choices) (q : Ref p) (cfg : Segments.Options) (policy : Core.RunPolicy)
    (banks : Array System.Row) (w : World) (h : State) (ticks : List Nat) (admit : Permit)
    (val : Option UInt64) (log : List Note) := Receipt lib e p cfg policy (startAt q banks) w h ticks admit val log h.words

end Vive.C.Sync.Source
