-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Step
import Vive.Core.Reference.Interleaving.Execution

/-! Replay the method’s complete mixed trace of inline buffer instructions and provider calls, including the exact typed frame and ledger after each transition. The entry consists of the method’s ordinary arguments and vacant locals. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Scheduler (World)
open Segments (Clock span)
open Runtime (Installed driver)
variable {p : Core.Checked} {x : Sample} {op : Role} {ref_ : Ref p}
variable {options : Options} {lib : Installed text} {e : Runtime.Choices} {s last : State}

def initial (q : Ref p) (op : Role) : Cursor p := .first q (inputs op)
def start (q : Ref p) (op : Role) := Segments.walk (scan p) (initial q op)
abbrev post := Trace.post (p := p) edge
def route (q : Ref p) (r : Role) (xs : List Call) := xs.foldlM post (start q r).head

def entry (q : Core.CheckedProc) (x : Sample) (r : Role) (banks : Array System.Row) := Execution.start q (args x r) banks

abbrev Fresh (q : Ref p) := Trace.Fresh q

theorem runs (ok : Fresh ref_) (plan : route ref_ op xs = some dest) (supply : Stream lib e x s xs last)
    {w : World} (mem : w.memory = s.mem) (clk : Clock) :
    ∃ n next v, Hosted.run (driver lib e) p options x.policy (entry ref_.body x op banks) (w,s.host) (span clk 0 n) admit =
        .ok (next,v,last.host) ∧ At x dest next v last := by
  have first := Trace.begin_ ok (start ref_ op) (x.withMem s.mem) banks
  rw [cells,initial_eq] at first
  exact Trace.runs edge (x := x) plan (by simpa [protocol] using supply) first mem clk

end Vive.C.Sync.Carried.Typed
