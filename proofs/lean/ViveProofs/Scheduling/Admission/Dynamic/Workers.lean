-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Source
import ViveProofs.Scheduling.Admission.Dynamic.Monitor
import ViveProofs.Scheduling.Admission.Dynamic.Paths
import ViveProofs.Scheduling.Admission.Dynamic.Return
import Vive.Compiler.Inspect
import ViveProofs.Expressions.Progress.Inputs

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet emitted resultWidth Verifier)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program Actuals aligned returned callArgs)
open Interleaving
variable {p : Checked} {d : Hosted.Driver σ}

/-- The same selected entry has lexical and worker certificates.
    The former checks serial control flow. The latter checks
    each dynamically reachable worker and its operands. -/
structure Workers (src : Vive.Compiler.Correspondence.Lexical.Borrowed.Program) (p : Checked)
    (name target : String) (nominal := false) extends Sequential src p name target nominal where
  parallel : Interference.Certificate (Vive.Compiler.Inspect.declarations p) p target
  replayable : Serial.replayable p

def workers (s : Sequential src p name target nominal) : Result (Workers src p name target nominal) := do
  let parallel ← Interference.certify (Vive.Compiler.Inspect.declarations p) p target
  if replay : Serial.replayable p then return ⟨s,parallel,replay⟩
  throw "missing a dispatch for serial reconstruction"

def Session.Finished (e : Session σ) (b : Bits) (ticks : List Nat) (tag : Machine.Stop) (m : Memory) (r : Bits) :=
  ∃ hs bs w, e.path b ticks (.returned tag hs bs) (w,e.host) r ∧ w.memory = m

namespace Workers
variable (c : Workers src p name target nominal)

theorem worker_eq : c.parallel.scope.proc = c.proc := Option.some.inj (c.parallel.scope.resolved.symm.trans c.selected)

theorem lookup : Machine.findProc p target = .ok c.proc := by rw [Machine.findProc,c.selected]

abbrev args (xs : Actuals) := callArgs xs (resultWidth c.proc)

abbrev engine (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (h : σ) (xs : Actuals) (m : Memory) :=
  Session.boot p cfg policy c.proc (c.args xs) m d h

theorem boot_eq : boot c.parallel d cfg policy (c.args xs) m h = c.engine d cfg policy h xs m := by
  unfold engine boot
  rw [c.worker_eq]

theorem typed (inputs : aligned c.proc xs) : FrameOccupancy.Composition.Inputs p.records c.parallel.scope.proc.decl (c.args xs) := by
  have given : aligned c.lexical.entry.proc xs := by rw [c.toSequential.worker]; exact inputs
  have v := ViveProofs.Expressions.Progress.typed c.lexical given
  rw [c.worker_eq]
  rw [c.toSequential.worker] at v
  exact v

theorem model (inputs : aligned c.proc xs) : (c.engine d cfg policy h xs m).Model := by
  rw [←boot_eq]
  exact monitor c.parallel (c.typed inputs)

theorem initial : (c.engine d cfg policy h xs m).origin bits = Serial.current (entry c.proc xs) [] (m,bits) := rfl

/-- A complete execution on the stream, with the exact source
    packet, borrowed cells, final memory and unused choices. -/
def Done (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (h : σ) (xs : Actuals)
    (m : Memory) (bits : Bits) (packet : Option Packet) (n : Memory) (rest : Bits) (ticks : List Nat) :=
  ∃ slots, (c.engine d cfg policy h xs m).Finished bits ticks (.returned packet.isSome slots) n rest ∧
    emitted xs.length (resultWidth c.proc) packet slots ∧ returned xs slots

end Workers

end ViveProofs.Scheduling.Admission.Dynamic
