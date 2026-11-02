-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Patterns
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.CountedMap
import Vive.Core.Optimize.Calls
import Vive.Core.Optimize.Versions
import Vive.Core.CallBounds.Plan
import Vive.Core.BytePrefix
import Vive.Core.Optimize.CounterCycles
import Vive.Core.Optimize.CountedAccess
import Vive.Core.WindowBounds
import Vive.Core.FixedBytePlan
import Vive.Core.Difference.Plan
import Vive.Core.Optimize.FixedGroups.Preflight
import Vive.Core.Optimize.Compaction.Vacancy
import Vive.Core.CursorBounds
import Vive.Core.WordNarrow
import Vive.Core.WordDemand
import Vive.Core.LowWordPlan
import Vive.Core.WordInputs.Select
import Vive.Core.SignedProductPlan
import Vive.Core.StripLoop
import Vive.Core.Optimize.BoundedCopy
import Vive.Core.Optimize.StructuredLoop.Plan

namespace Vive.Core.Optimizer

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
  patterns : Patterns proc
  inlineCalls : List Nat := []
  countedMap : Option CountedMap.Selection := none
  narrowWordExtrema : Bool := false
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
  let localBounds : Array BoundsAt := p.code.mapIdx fun pc ins => Id.run do
    let some a := Access.atInstr ins | return ({} : BoundsAt)
    let bytes := match a.kind with
      | .bytes =>
        match a.index with
        | .lit i => fixed.admits pc a.owner (i.toNat+a.width)
        | .reg i => fixed.admitsIndex pc a.owner i a.width ||
          (arity && groups.any (·.admits pc a.owner i a.width))
      | _ => false
    let ranged := fun hot => a.width == 1 && w.ranges.admits hot pc a.owner a.index
    let plain := base[pc]?.getD false || bytes || ranged false ||
      (a.width == 1 && window.any (·.admits pc a.owner a.index))
    let guarded := plain || ranged true
    let full := guarded || ((ins matches .step (.store ..) ..) && w.stores.any (·.admits pc a.owner a.index))
    return ⟨plain,guarded,full⟩
  let gaps := GapPlan.planAccesses p fun pc => localBounds[pc]!.ordinary
  let bounds := if gaps.certificate.isNone then localBounds else localBounds.mapIdx fun pc b =>
    if !b.ordinary && (GapPlan.access pc p.code[pc]!).any (fun u =>
        gaps.proveGap pc u.high u.low u.width) then ⟨true,true,true⟩ else b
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
    toWorker := worker, patterns := Patterns.analyze graph p, bounds, version, checkedInputs, narrowWords := if arity then narrow else [],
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
  let contexts := ContextCalls.plan called.graph
  let maps := CountedMap.plan called.graph
  let procedures := (CallBounds.plan called.graph).map fun w =>
    let name := w.proc.decl.name
    let selected := maps.find? (·.name == name)
    { plan called.graph inputs w (bounds.get! name) with
      inlineCalls := (contexts.lookup name).getD []
      countedMap := selected
      narrowWordExtrema := maps.any (·.orderedHelper == some name) }
  return ⟨called,inputs,procedures⟩

end Vive.Core.Optimizer
