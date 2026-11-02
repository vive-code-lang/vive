-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Optimize.Calls
import Vive.Values.Optimize.Versions
import Vive.Values.CallBounds.Plan
import Vive.Values.BytePrefix
import Vive.Values.Optimize.CounterCycles
import Vive.Values.Optimize.CountedAccess
import Vive.Values.WindowBounds
import Vive.Values.FixedBytePlan
import Vive.Values.RemainingPlan
import Vive.Values.Optimize.FixedGroups.Preflight
import Vive.Values.Optimize.Compaction.Vacancy
import Vive.Values.CursorBounds
import Vive.Values.WordNarrow
import Vive.Values.WordDemand
import Vive.Values.LowWordPlan
import Vive.Values.WordInputs.Select
import Vive.Values.SignedProductPlan
import Vive.Values.StripLoop
import Vive.Values.Optimize.BoundedCopy
import Vive.Values.Optimize.StructuredLoop.Plan

namespace Vive.Values.Optimizer

inductive Body where
  | ordinary | guarded | full

structure BoundsAt where
  ordinary : Bool := false
  guarded : Bool := false
  full : Bool := false
  deriving Inhabited

def BoundsAt.admits (b : BoundsAt) : Body → Bool
  | .ordinary => b.ordinary
  | .guarded => b.guarded
  | .full => b.full

structure Procedure extends CallBounds.Worker where
  bounds : Array BoundsAt
  version : Option Version
  checkedInputs : Option (List Nat)
  narrowWords : List Nat
  lowCandidates : List Nat
  lowWords : List Nat
  storedWords : StoredWord.Plan proc
  signedProducts : SignedProduct.Plan proc
  cycles : CounterCycles.Analysis proc
  counted : List (CountedAccess.Loop proc storedWords)
  bytePrefix : Option (BytePrefix.Entry proc)
  strips : List (StripLoop.Loop proc)
  boundedCopies : List (BoundedCopy.Site proc)
  structuredLoops : List (StructuredLoop.Loop proc)
  cursors : CursorBounds.Plan proc
  vacancies : CursorVacancy.Plan proc

def Procedure.inBounds (p : Procedure) (pc : Nat) (body := Body.ordinary) : Bool :=
  (p.bounds[pc]?).any (·.admits body)

private def plan (graph : Checked) (inputs : InputPlan) (w : CallBounds.Worker) (base : Array Bool) : Procedure := Id.run do
  let p := w.proc
  let narrow := WordNarrow.select graph p
  let cursors := CursorBounds.select p
  let groups := FixedGroups.Preflight.analyze p
  let arity := (!narrow.isEmpty || !cursors.isEmpty || !groups.isEmpty) && Reference.incomingArity graph p
  let window := Window.select p
  let fixed := FixedBytes.analyze p
  let remaining := Remaining.analyze p
  let bounds := p.code.mapIdx fun pc ins => Id.run do
    let some a := Access.atInstr ins | return ({} : BoundsAt)
    let bytes := match ins with
      | .step (.byteLoad ..) .. | .step (.byteStore ..) .. | .step (.octetLoad ..) .. =>
        match a.index with
        | .lit i => fixed.admits pc a.owner (i.toNat+a.width)
        | .reg i => fixed.admitsIndex pc a.owner i a.width || remaining.admits pc a.owner a.index a.width ||
          (arity && groups.any (·.admits pc a.owner i a.width))
      | _ => false
    let ranged := fun hot => a.width == 1 && w.ranges.admits hot pc a.owner a.index
    let plain := base[pc]?.getD false || bytes || ranged false ||
      (a.width == 1 && window.any (·.admits pc a.owner a.index))
    let guarded := plain || ranged true
    let full := guarded || ((ins matches .step (.store ..) ..) && w.stores.any (·.admits pc a.owner a.index))
    return ⟨plain,guarded,full⟩
  let version := loopVersion p inputs (bounds.map (·.ordinary))
  let worker := {w with
    ranges := if version.isSome then {} else w.ranges
    stores := if version.isSome then none else w.stores
    callers := if version.isSome then [] else w.callers}
  let checkedInputs := if !worker.ranges.guarded.isEmpty && Range.outlinesFallback worker.ranges.guards then
    some (if p.decl.body.any (·.tailCall) then [] else WordInputs.select p) else none
  let joined := Parallel.hasGate p
  let low := if joined then [] else LowWord.select p
  let storedWords := StoredWord.analyze p
  let storage := if joined then low else (WordDemand.analyze p storedWords).elim low fun c =>
    if low.all (WordDemand.narrow c.mask) then c.locals else low
  return {
    toWorker := worker, bounds, version, checkedInputs, narrowWords := if arity then narrow else [],
    lowCandidates := low, lowWords := storage, storedWords, signedProducts := SignedProduct.analyze p,
    cycles := CounterCycles.analyze p, counted := CountedAccess.select p storedWords, bytePrefix := BytePrefix.entry? p,
    strips := StripLoop.select p low, boundedCopies := BoundedCopy.select p,
    structuredLoops := if joined then [] else StructuredLoop.select p,
    cursors := if arity then cursors else [], vacancies := CursorVacancy.select p}

structure Program extends CallPlan where
  inputs : InputPlan
  procedures : List Procedure

/-- Optimize every concrete Core body at its original checked PCs. Frame and
    target choices consume this result after the interprocedural facts close. -/
def run (graph : Checked) (root : String) (freshBanks := true) : Result Program := do
  let retained := if graph.procs.any (fun q => q.code.any fun i => i matches .step (.call ..) ..)
    then InputPlan.analyze graph else {}
  let mut bounds : Std.HashMap String (Array Bool) := {}
  let mut procs := #[]
  for q in graph.procs do
    let (p,b) ← simplifyAccesses (constants q retained) retained
    procs := procs.push p
    bounds := bounds.insert p.decl.name b
  let called ← calls {graph with procs := procs.toList} root freshBanks
  let inputs := InputPlan.analyze called.graph
  let procedures := (CallBounds.plan called.graph).map fun w => plan called.graph inputs w (bounds.get! w.proc.decl.name)
  return ⟨called,inputs,procedures⟩

end Vive.Values.Optimizer
