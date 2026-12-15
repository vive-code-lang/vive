-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Typed
import Vive.Compiler.Optimization.Selected.Synchronized
import Vive.Core.Reference.Interleaving.Agreement

/-! When the last scheduling construct disappears, a prepared
fork or allocation can still run in both engines. Compose the proof of
its scheduled behavior with the prepared graph’s serial replay. -/
namespace Vive.Compiler.Optimization.Selected
open Core Reference
open FrameOccupancy.Composition (Inputs)
open Banks (scheduled)
open Correspondence.Link (SameFrame)

theorem input_frame (ok : SameFrame a b) (h : Inputs records a args) : Inputs records b args :=
  (SameFrame.symm ok).inputs h

structure Switched (p q : Checked) (name : String) where
  pair : Banks.Certificate p q name
  serial : Interleaving.Bridge.Certificate q name
  before : scheduled p
  after : scheduled q = false
  records : p.records = q.records

def switched? (p q : Checked) (name : String) (choices : List Worker) : Option (Switched p q name) := do
  if engines : scheduled p ∧ scheduled q = false ∧ p.records = q.records then
    let pair ← Banks.inspect p q name choices
    let serial ← (Interleaving.Bridge.certify q name).toOption
    return ⟨pair,serial,engines.1,engines.2.1,engines.2.2⟩
  none

structure Replayed (p q : Checked) (name : String) where
  workers : Scheduled.Certificate p q name true
  source : Interleaving.Agreement.Certificate p name
  target : Interleaving.Agreement.Certificate q name
  records : p.records = q.records

def replayed? (p q : Checked) (name : String) : Option (Replayed p q name) := do
  let pair ← Scheduled.select p q name true
  if same : p.records = q.records then
    return ⟨pair,← (Interleaving.Agreement.certify p name).toOption,← (Interleaving.Agreement.certify q name).toOption,same⟩
  none

inductive Comparison (p q : Checked) (name : String) where
  | direct (proof : Certificate p q name)
  | switched (proof : Switched p q name)
  | replayed (proof : Replayed p q name)

namespace Comparison

def arbitrary : Comparison p q name → Bool
  | .direct _ | .replayed _ => true
  | .switched c => c.serial.arbitrary

def before : Comparison p q name → CheckedProc
  | .direct c => c.before
  | .switched c => c.pair.before
  | .replayed c => c.workers.worker.before

def after : Comparison p q name → CheckedProc
  | .direct c => c.after
  | .switched c => c.pair.after
  | .replayed c => c.workers.worker.after

theorem source (c : Comparison p q name) : p.findProc? name = some c.before := by
  cases c with
  | direct c => exact c.source
  | switched c => exact c.pair.source
  | replayed c => exact c.workers.worker.source

theorem target (c : Comparison p q name) : q.findProc? name = some c.after := by
  cases c with
  | direct c => exact c.target
  | switched c => exact c.pair.target
  | replayed c => exact c.workers.worker.target

end Comparison

end Vive.Compiler.Optimization.Selected
