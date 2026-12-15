-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Step
import Vive.C.Sync.Lock.Repetition
import Vive.Core.Reference.Interleaving.Execution

/-! Replay a finite common trace through the actual typed scheduler. Each local or provider transition advances through the subsequent private segment, yielding a concrete number of hosted instructions under any clock and launch policy. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Segments (Clock span)
open Scheduler (World)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

abbrev Ref := Segments.ProcRef
variable {ref_ : Ref p}

def input : Frame := #[field param,.vacant]
def initial (q : Ref p) : Cursor p := .first q input
def start (q : Ref p) (cfg : Config) (b : Bool) := Segments.walk (reader cfg b p) (initial q)

abbrev post (c : Config) (b : Bool) := Trace.post (p := p) (edge c b)
def route (q : Ref p) (c : Config) (tag : Bool) (xs : List (Message Term)) := xs.foldlM (post c tag) (start q c tag).head

abbrev mapped (x : Sample cfg b) (xs : List (Message Term)) := xs.map (Message.map x.eval)

def entry (q : Ref p) (n : UInt64) (banks : Array System.Row) := Execution.start q.body #[some (.word n),none] banks

abbrev Fresh (q : Ref p) := Trace.Fresh q

theorem runs (ok : Fresh ref_) (plan : route ref_ cfg b xs = some dest) (supply : Stream lib e x.policy s (mapped x xs) last)
    {w : World} (mem : w.memory = s.mem) (clk : Clock) :
    ∃ n next v, Hosted.run (driver lib e) p options x.policy (entry ref_ x.n banks) (w,s.host) (span clk 0 n) admit =
        .ok (next,v,last.host) ∧ At x dest next v last := by
  have first := Trace.begin_ ok (start ref_ cfg b) (x.withMem s.mem) banks
  exact Trace.runs (edge cfg b) (x := x) plan supply first mem clk

end Vive.C.Sync.Lock.Typed
