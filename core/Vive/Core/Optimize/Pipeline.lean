-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.Calls
import Vive.Core.Optimize.Initialization
import Vive.Core.Optimize.BitDemand.Calls
import Vive.Core.Optimize.Loops.Plan
import Vive.Core.Optimize.Loops.Inputs
import Vive.Core.CallBounds.Plan
import Vive.Core.WindowBounds
import Vive.Core.FixedBytePlan
import Vive.Core.BytePrefix
import Vive.Core.Difference.Plan
import Vive.Core.Optimize.FixedGroups.Preflight
import Vive.Core.Optimize.Compaction.Vacancy
import Vive.Core.CursorBounds
import Vive.Core.WordNarrow
import Vive.Core.WordDemand
import Vive.Core.LowWordPlan
import Vive.Core.WordInputs.Select
import Vive.Core.SignedProductPlan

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
  bitDemand : BitDemand.Plan := {}
  callContext : Option ContextCalls.Choice := none
  freshOwners : Initialization.Plan := {}
  inlineCalls : List Nat := []
  bounds : Array BoundsAt
  checkedInputs : Option (List Nat)
  bytePrefix : Option (BytePrefix.Entry proc)
  narrowWords : List Nat
  lowCandidates : List Nat
  lowWords : List Nat
  storedWords : StoredWord.Plan proc
  loops : Loops.Plans proc storedWords
  signedProducts : SignedProduct.Plan proc
  cursors : CursorBounds.Plan proc
  vacancies : CursorVacancy.Plan proc

def Procedure.inBounds (p : Procedure) (pc : Nat) (body := Body.ordinary) : Bool :=
  (p.bounds[pc]?).any (·.admits body)

private def plan (graph : Checked) (procedures : Thunk (Std.HashMap String CheckedProc)) (inputs : InputPlan) (effects : Loops.EffectPlan)
    (storageProofs : Thunk Loops.Storage.Prepared)
    (wordInputs : Loops.Inputs) (demands : Std.HashMap String BitDemand.Plan)
    (w : CallBounds.Worker) (info : Loops.Info w.proc) (base : Array Bool) : Procedure := Id.run do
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
  let checkedInputs := if !w.ranges.guarded.isEmpty && Range.outlinesFallback w.ranges.guards then
    some (if p.decl.body.any (·.tailCall) then [] else WordInputs.select p) else none
  let joined := Parallel.hasGate p
  let low := if joined then [] else LowWord.select p
  let storedWords := StoredWord.analyze p
  let storage := if joined then low else (WordDemand.analyze p storedWords).elim low fun c =>
    if low.all (WordDemand.narrow c.mask) then c.locals else low
  let analysis := Loops.analyze p info effects gaps (wordInputs.atHeader p) fun pc => bounds[pc]!.ordinary
  let bounds := if analysis.entryBounds.isEmpty then bounds else bounds.mapIdx fun pc b =>
    if analysis.entryBounds.contains pc then ⟨true,true,true⟩ else b
  let recipes := Loops.Recipes.plan p analysis.info inputs (bounds.map (·.ordinary)) storedWords low
  let loops := Loops.plan graph p analysis recipes effects storageProofs fun pc => bounds[pc]!.ordinary
  return {
    toWorker := w, bitDemand := demands.getD p.decl.name {},
    freshOwners := Initialization.select procedures p, bounds, checkedInputs, bytePrefix := BytePrefix.entry? p, narrowWords := if arity then narrow else [],
    lowCandidates := low, lowWords := storage, storedWords, signedProducts := SignedProduct.analyze p,
    loops,
    cursors := if arity then cursors else [], vacancies := CursorVacancy.select p}

structure Program extends CallPlan where
  inputs : InputPlan
  procedures : List Procedure

/-- Optimize every concrete Core body at its original checked PCs. Frame and
    target choices consume this result after the interprocedural facts close. -/
def run (graph : Checked) (root : String) (freshBanks := true) (policy : Loops.PolicyFile := {}) : Result Program := do
  let retained := if graph.procs.any (fun q => q.code.any fun i => i matches .step (.call ..) ..)
    then InputPlan.analyze graph else {}
  let mut bounds : Std.HashMap String (Array Bool) := {}
  let mut procs := #[]
  for q in graph.procs do
    let (p,b) ← simplifyAccesses (constants q retained) retained
    procs := procs.push p
    bounds := bounds.insert p.decl.name b
  let specialized := ContextCalls.prepare {graph with procs := procs.toList} root retained
  for (name,c) in specialized.choices do
    if name != c.source then bounds := bounds.insert name (bounds.get! c.source)
  let called ← calls specialized.graph root freshBanks
  let inputs := InputPlan.analyze called.graph
  let effects := Loops.EffectPlan.build called.graph inputs
  let workers := (CallBounds.plan called.graph).map fun w =>
    (⟨w,Loops.discover w.proc⟩ : Sigma fun w : CallBounds.Worker => Loops.Info w.proc)
  let wordInputs := if workers.any (fun w => !w.2.regions.isEmpty || w.1.proc.code.any (fun
    | .step (.byteLoad _ _ _ l) .. | .step (.octetLoad _ _ _ l) .. => l.bytes > 1
    | _ => false))
    then Loops.Inputs.build called.graph root (some inputs) (Loops.Lanes.Helpers.wordOutputs? effects) else {}
  let demands := BitDemand.program called.graph root wordInputs.arguments
  let storage := Thunk.mk fun _ => Loops.Storage.prepare called.graph root effects bounds
  let byName := Thunk.mk fun _ => called.graph.proceduresByName
  let procedures := workers.map fun ⟨w,info⟩ =>
    plan called.graph byName inputs effects storage wordInputs demands w info (bounds.get! w.proc.decl.name)
  let procedures := procedures.map fun w =>
    {w with inlineCalls := ContextCalls.hints specialized.choices w.proc, callContext := specialized.choices[w.proc.decl.name]?}
  let procedures := if policy.isEmpty then procedures else procedures.map fun w =>
    let localPrices := policy.getD w.proc.decl.name {}
    let defaults := policy.getD "*" {}
    let inheritTile := fun (p d : Loops.Policy) => {p with tileTarget := p.tileTarget.orElse fun _ => d.tileTarget}
    let policies := {localPrices with c := inheritTile localPrices.c defaults.c, rust := inheritTile localPrices.rust defaults.rust}
    {w with loops := {w.loops with policies}}
  return ⟨called,inputs,procedures⟩

end Vive.Core.Optimizer
