-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Step
import Vive.C.Sync.Lock.Repetition
import Vive.Core.Reference.Interleaving.Execution

/-! Replay a finite common trace through the actual typed scheduler. Each local or provider transition advances through the subsequent private segment, yielding a concrete number of hosted instructions under any clock and launch policy. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

abbrev Ref := Segments.ProcRef
variable {ref_ : Ref p} {u : Head p}

def input : Frame := #[field param,.vacant]
def initial (q : Ref p) : Cursor p := .first q input
def start (q : Ref p) (cfg : Config) (b : Bool) := Segments.walk (reader cfg b p) (initial q)

def post (c : Config) (b : Bool) (at_ : Head p) (r : Message Term) := (edge c b at_ r).map Edge.next
def posts (c : Config) (b : Bool) (at_ : Head p) (xs : List (Message Term)) := xs.foldlM (post c b) at_
def route (q : Ref p) (c : Config) (tag : Bool) (xs : List (Message Term)) := posts c tag (start q c tag).head xs

abbrev mapped (x : Sample cfg b) (xs : List (Message Term)) := xs.map (Message.map x.eval)

theorem replay (plan : posts cfg b u xs = some dest) (supply : Stream lib e x.policy s (mapped x xs) last)
    (known : At x u task w s) (clk : Clock) (i : Nat) :
    ∃ n next v, Hosted.run (driver lib e) p options x.policy task (w,s.host) (span clk i n) admit = .ok (next,v,last.host) ∧
      At x dest next v last := by
  induction xs generalizing u s task w i with
  | nil => cases plan; cases supply; exact ⟨0,_,_,rfl,known⟩
  | cons a xs ih =>
    obtain ⟨_,first,tail⟩ := Option.bind_eq_some.mp plan
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some'.mp first
    cases supply with
    | cons permit more =>
      obtain ⟨_,_,semantic,after_⟩ := z.proof x lib e options admit clk i known permit
      obtain ⟨n,k,v,ran,end_⟩ := ih tail more after_ (i+z.length)
      exact ⟨z.length+n,k,v,Segments.adjoining semantic ran,end_⟩

def entry (q : Ref p) (n : UInt64) (banks : Array System.Row) := Execution.start q.body #[some (.word n),none] banks

def Fresh (q : Ref p) := q.body.decl.capabilities.entry.used = false ∧ VacantLocals q.body q.body.decl.locals.length
instance : Decidable (Fresh ref_) := by unfold Fresh; infer_instance

private theorem begin_ (ok : Fresh ref_) (x : Sample cfg b) (banks : Array System.Row) :
    ∃ a, entry ref_ x.n banks = .active a ∧ (initial ref_).at (env x) a := by
  unfold entry Execution.start
  rw [Entry.ungranted _ ok.1]
  exact ⟨_,rfl,Segments.Cursor.begins (args := input) ok.2 (env x)⟩

theorem runs (ok : Fresh ref_) (plan : route ref_ cfg b xs = some dest) (supply : Stream lib e x.policy s (mapped x xs) last)
    {w : World} (mem : w.memory = s.mem) (clk : Clock) :
    ∃ n next v, Hosted.run (driver lib e) p options x.policy (entry ref_ x.n banks) (w,s.host) (span clk 0 n) admit =
        .ok (next,v,last.host) ∧ At x dest next v last := by
  let z := x.withMem s.mem
  let a := start ref_ cfg b
  obtain ⟨initial,begin_,ready⟩ := begin_ ok z banks
  obtain ⟨_,_,path,stay,owned⟩ := Segments.Delay.until (d := driver lib e) (cfg := options) (admit := admit) (h := s.host)
    (a.sound z initial ready) mem clk 0
  obtain ⟨n,t,v,ran,done_⟩ := replay (x := x) (options := options) (admit := admit) plan supply ⟨owned,stay⟩ clk (0+a.length)
  refine ⟨a.length+n,t,v,?_,done_⟩
  change entry ref_ x.n banks = _ at begin_
  rw [begin_]
  exact Segments.adjoining path ran

end Vive.C.Sync.Lock.Typed
