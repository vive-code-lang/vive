-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Selected.Synchronized
import Vive.Core.Reference.Interleaving.Agreement

/-! When the last scheduling construct disappears, a prepared
fork or allocation can still run in both engines. Compose the proof of
its scheduled behavior with the prepared graph’s serial replay. -/
namespace Vive.Compiler.Optimization.Selected
open Core Reference
open FrameOccupancy.Composition (Inputs)
open Banks (scheduled)
open Correspondence.Link (SameFrame Place places_slots)

private theorem parameter {i : Nat} {v : Slot} (ok : SameFrame a b) (right : b.args[i]? = some v) :
    ∃ u, a.args[i]? = some u ∧ u.ty = v.ty ∧ u.live = v.live := by
  have r := (List.getElem?_eq_some_iff.mp right).1
  have l : i < a.args.length := by rwa [ok.1]
  have eq := congrArg (fun ps : List Place => (ps[i]?).map (fun x => (x.ty,x.entry))) ok.2.1
  refine ⟨_,List.getElem?_eq_getElem l,?_⟩
  simpa only [places_slots,Proc.slots,List.getElem?_map,List.getElem?_append_left l,List.getElem?_append_left r,
    List.getElem?_eq_getElem l,right,Option.map,Option.some.injEq,Prod.mk.injEq] using eq

theorem input_frame (ok : SameFrame a b) (h : Inputs records a args) : Inputs records b args := by
  refine ⟨h.arity.trans ok.1,?_,?_,?_⟩
  · intro i v right
    obtain ⟨u,left,_,mode⟩ := parameter ok right
    exact (h.present _ _ left).trans mode
  · intro i v right live view
    obtain ⟨u,left,ty,mode⟩ := parameter ok right
    exact h.views _ _ left (mode.trans live) (by rwa [ty])
  · intro i v right live
    obtain ⟨u,left,ty,mode⟩ := parameter ok right
    rw [←ty]
    exact h.stored _ _ left (mode.trans live)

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
