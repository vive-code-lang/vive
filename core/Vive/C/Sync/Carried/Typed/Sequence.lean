-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Step
import Vive.Core.Reference.Interleaving.Execution

/-! Replay the method’s complete mixed trace of inline buffer instructions and provider calls, including the exact typed frame and ledger after each transition. The entry consists of the method’s ordinary arguments and vacant locals. -/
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
variable {options : Options} {ref_ : Ref p} {op : Role} {u : Head p} {s last : State}

def initial (q : Ref p) (op : Role) : Cursor p := .first q (inputs op)
def start (q : Ref p) (op : Role) := Segments.walk (scan p) (initial q op)
def post (at_ : Head p) (r : Call) := (edge at_ r).map Edge.next
def posts (at_ : Head p) (xs : List Call) := xs.foldlM post at_
def route (q : Ref p) (r : Role) (xs : List Call) := posts (start q r).head xs

theorem replay (plan : posts u xs = some dest) (supply : Stream lib e x s xs last)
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

def entry (q : Core.CheckedProc) (x : Sample) (r : Role) (banks : Array System.Row) := Execution.start q (args x r) banks

def Fresh (q : Ref p) := q.body.decl.capabilities.entry.used = false ∧ VacantLocals q.body q.body.decl.locals.length
instance : Decidable (Fresh ref_) := by unfold Fresh; infer_instance

private theorem begin_ (ok : Fresh ref_) (x : Sample) (banks : Array System.Row) :
    ∃ a, entry ref_.body x op banks = .active a ∧ (initial ref_ op).at (world x) a := by
  unfold entry Execution.start
  rw [Entry.ungranted _ ok.1,←initial_eq x op]
  exact ⟨_,rfl,Segments.Cursor.begins (args := inputs op) ok.2 (world x)⟩

theorem runs (ok : Fresh ref_) (plan : route ref_ op xs = some dest) (supply : Stream lib e x s xs last)
    {w : World} (mem : w.memory = s.mem) (clk : Clock) :
    ∃ n next v, Hosted.run (driver lib e) p options x.policy (entry ref_.body x op banks) (w,s.host) (span clk 0 n) admit =
        .ok (next,v,last.host) ∧ At x dest next v last := by
  let z := x.withMem s.mem
  let a := start ref_ op
  obtain ⟨initial,begin_,ready⟩ := begin_ (op := op) ok z banks
  obtain ⟨_,_,path,stay,owned⟩ := Segments.Delay.until (d := driver lib e) (cfg := options) (admit := admit) (h := s.host)
    (a.sound z initial ready) mem clk 0
  obtain ⟨n,t,v,ran,done_⟩ := replay (x := x) (options := options) (admit := admit) plan supply ⟨owned,stay⟩ clk (0+a.length)
  refine ⟨a.length+n,t,v,?_,done_⟩
  have arg_ : args z op = args x op := by cases op <;> rfl
  unfold entry at begin_ ⊢
  rw [arg_] at begin_
  rw [begin_]
  exact Segments.adjoining path ran

end Vive.C.Sync.Carried.Typed
