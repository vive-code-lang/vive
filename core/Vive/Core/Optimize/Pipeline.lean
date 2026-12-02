-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Options
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.Calls
import Vive.Core.Optimize.Initialization
import Vive.Core.Optimize.Borrows
import Vive.Core.Optimize.Variants
import Vive.Core.Optimize.BitDemand.Calls
import Vive.Core.Optimize.Loops.Plan
import Vive.Core.Optimize.Loops.Inputs
import Vive.Core.CallBounds.Plan
import Vive.Core.WindowBounds
import Vive.Core.BytePrefix
import Vive.Core.Difference.Plan
import Vive.Core.Optimize.FixedGroups.Preflight
import Vive.Core.Optimize.Compaction.Vacancy
import Vive.Core.CursorBounds
import Vive.Core.WordNarrow
import Vive.Core.WordDemand
import Vive.Core.LowWordPlan
import Vive.Core.WordInputs.Select

namespace Vive.Core.Optimizer

inductive Body where
  | ordinary | guarded | full

/-- The first sufficient proof determines which worker bodies may omit the check. -/
inductive BoundsAt where
  | unknown | simplified | preflight | range | window | difference | entry | callWindow | guardedRange | fullStore
  deriving BEq, Inhabited

def BoundsAt.admits : BoundsAt → Body → Bool
  | .unknown, _ | .guardedRange, .ordinary => false
  | .fullStore, .full => true
  | .fullStore, _ => false
  | _, _ => true

def BoundsAt.ordinary (b : BoundsAt) := b.admits .ordinary

def BoundsAt.producer : BoundsAt → String
  | .unknown => "checked fallback"
  | .simplified => "access simplification"
  | .preflight => "fixed-group preflight"
  | .range => "worker range"
  | .window => "window bound"
  | .difference => "difference-bounds"
  | .entry => "loop entry"
  | .callWindow => "incoming byte extent"
  | .guardedRange => "guarded worker range"
  | .fullStore => "full worker store"

structure Inspection (p : CheckedProc) where
  differences : GapPlan.Plan p

structure Procedure extends CallBounds.Worker where
  wordGuards : Bool := true
  deriveFolds : Bool := true
  loopLowering : Bool := true
  inspection : Option (Inspection proc) := none
  caseDecisions : Array (Option Bool) := #[]
  bitDemand : BitDemand.Plan := {}
  wordDecisions : Std.HashMap Nat Bool := {}
  callContext : Option ContextCalls.Choice := none
  freshOwners : Initialization.Plan := {}
  bounds : Array BoundsAt
  checkedInputs : Option (List Nat)
  bytePrefix : Option (BytePrefix.Entry proc)
  narrowWords : List Nat
  lowCandidates : List Nat
  lowWords : Std.HashSet Nat
  storedWords : StoredWord.Plan proc
  loops : Loops.Plans proc storedWords
  cursors : CursorBounds.Plan proc
  vacancies : CursorVacancy.Plan proc

def Procedure.inBounds (p : Procedure) (pc : Nat) (body := Body.ordinary) : Bool :=
  (p.bounds[pc]?).any (·.admits body)

private def plan (graph : Checked) (procedures : Thunk (Std.HashMap String CheckedProc)) (inputs : InputPlan) (effects : EffectPlan)
    (storageProofs : Thunk Loops.Storage.Prepared)
    (wordInputs : Loops.Inputs) (demands : Std.HashMap String BitDemand.Plan)
    (w : CallBounds.Worker) (info : Loops.Info w.proc) (base : Array Bool) (options : Options) : Procedure := Id.run do
  let p := w.proc
  let narrow := WordNarrow.select graph p
  let cursors := CursorBounds.select p
  let groups := FixedGroups.Preflight.analyze p
  let arity := (!narrow.isEmpty || !cursors.isEmpty || !groups.isEmpty) && Reference.incomingArity graph p
  let window := Window.select p
  let ranged := fun hot pc (a : Access) => a.width == 1 && w.ranges.admits hot pc a.owner a.index
  let storedWords := StoredWord.analyze p
  let extents := if options.accesses then wordInputs.extents.getD p.decl.name [] else []
  let localProof := fun pc (a : Access) => Id.run do
    if let some n := extents.lookup a.owner then
      if a.kind == .bytes && (storedWords.upper? pc a.index).any (fun i => i + a.width ≤ n) then
        return BoundsAt.callWindow
    if base[pc]?.getD false then return BoundsAt.simplified
    let grouped := a.kind == .bytes && arity && (match a.index with
      | .reg i => groups.any (·.admits pc a.owner i a.width)
      | .lit _ => false)
    if grouped then return .preflight
    if ranged false pc a then return .range
    if a.width == 1 && window.any (·.admits pc a.owner a.index) then return .window
    if ranged true pc a then return .guardedRange
    if (p.code[pc]! matches .step (.store ..) ..) && w.stores.any (·.admits pc a.owner a.index) then return .fullStore
    return .unknown
  let localBounds := p.code.mapIdx fun pc ins => (Access.atInstr ins).elim BoundsAt.unknown (localProof pc)
  let gaps := if options.differenceBounds then GapPlan.planAccesses p (fun pc => localBounds[pc]!.ordinary) else {}
  let bounds := if gaps.certificates.isEmpty && gaps.answers.facts.isEmpty && gaps.additional.isNone then localBounds else localBounds.mapIdx fun pc b =>
    if !b.ordinary && (GapPlan.access pc p.code[pc]!).any gaps.proves then .difference else b
  let checkedInputs := if !w.ranges.guarded.isEmpty && Range.outlinesFallback w.ranges.guards then
    some (if p.decl.body.any (·.tailCall) then [] else WordInputs.select p) else none
  let joined := Parallel.hasGate p
  let low := if joined then [] else LowWord.select p
  let storage := if joined then low else (WordDemand.analyze p storedWords).elim low fun c =>
    if low.all (WordDemand.narrow c.mask) then c.locals else low
  let bitDemand := demands.getD p.decl.name {}
  let wordDecisions := if demands.contains p.decl.name || info.regions.isEmpty then bitDemand.decisions else
    (SSA.WordFacts.decisions (SSA.WordFacts.contextOf p (wordInputs.arguments p.decl.name))).run' {}
  let analysis := Loops.analyze p info effects gaps (wordInputs.atHeader p) (fun pc => bounds[pc]!.ordinary) wordDecisions
  let bounds := if analysis.entryBounds.isEmpty then bounds else bounds.mapIdx fun pc b =>
    if !b.ordinary && analysis.entryBounds.contains pc then .entry else b
  let recipes := Loops.Recipes.plan p analysis.info inputs effects (bounds.map (·.ordinary)) storedWords low
  let loops := Loops.plan graph p analysis recipes effects storageProofs fun pc => bounds[pc]!.ordinary
  let wordDecisions := loops.wordTests.fold (init := wordDecisions) fun m pc => m.insert pc true
  return {
    toWorker := w, wordDecisions, wordGuards := options.wordGuards, deriveFolds := options.deriveFolds, loopLowering := options.loopLowering,
    inspection := if options.observeBounds == some p.decl.name then some ⟨gaps⟩ else none, caseDecisions := if options.variants then Variants.decisions graph.records p else #[], bitDemand,
    freshOwners := Initialization.select procedures p, bounds, checkedInputs, bytePrefix := BytePrefix.entry? p, narrowWords := if arity then narrow else [],
    lowCandidates := low, lowWords := .ofList storage, storedWords,
    loops,
    cursors := if arity then cursors else [], vacancies := CursorVacancy.select p graph}

structure Program extends CallPlan where
  effects : EffectPlan
  inputs : InputPlan
  procedures : List Procedure

def retainedInputs (graph : Checked) : InputPlan :=
  if graph.procs.any (fun q => q.code.any (fun i => i matches .step (.call ..) ..)) then InputPlan.analyze graph else {}

inductive RewriteStage where
  | input | borrows | constants | accesses
  deriving BEq

def RewriteStage.parse? : String → Option RewriteStage
  | "input" => some .input | "borrows" => some .borrows | "constants" => some .constants
  | "accesses" => some .accesses | _ => none

private def lowerAccesses (q : CheckedProc) (inputs : InputPlan) (effects : EffectPlan) : CheckedProc := Id.run do
  let some flow := q.graph.flow.get.toOption | return q
  if flow.calls.isEmpty then return q
  let arms := Thunk.mk fun _ => Parallel.workerCalls q
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    let .step (.call name [] args []) yes no := q.code[pc] | continue
    let some r := effects.exactAccess? name | continue
    if arms.get.contains pc then continue
    let some op := r.apply args | continue
    code := code.set! pc (.step op yes no)
    changed := true
  return if changed then q.withCode code (inputs.getD · []) else q

/-- A probe stops at the same rewrite boundary used by ordinary compilation.
    The default path retains only the current graph. -/
def rewriteThrough (q : CheckedProc) (inputs : InputPlan) (effects : EffectPlan)
    (o : Options) (stage := RewriteStage.accesses) : Result (CheckedProc × Array Bool) := do
  if stage == .input then return (q,#[])
  let q := if o.borrows then Borrows.lower q inputs else q
  if stage == .borrows then return (q,#[])
  let q := if o.constants then constants q inputs else q
  if stage == .constants then return (q,#[])
  if o.accesses then simplifyAccesses (lowerAccesses q inputs effects) inputs effects else return (← prune q,#[])

structure CallStage where
  called : CallPlan
  choices : Std.HashMap String ContextCalls.Choice
  bounds : Std.HashMap String (Array Bool)

def throughCalls (graph : Checked) (root : String) (freshBanks : Bool) (options : Options)
    (ctx : EffectContext := {}) : Result CallStage := do
  let retained := retainedInputs graph
  let effects := EffectPlan.build graph retained ctx
  let mut bounds : Std.HashMap String (Array Bool) := {}
  let mut procs := #[]
  for q in graph.procs do
    let (p,b) ← rewriteThrough q retained effects options
    procs := procs.push p
    bounds := bounds.insert p.decl.name b
  let rewritten := {graph with procs := procs.toList}
  let specialized := if options.contexts then ContextCalls.prepare rewritten root retained else ⟨rewritten,{}⟩
  for (name,c) in specialized.choices do
    if name != c.source then bounds := bounds.insert name (bounds.get! c.source)
  let called ← calls specialized.graph root freshBanks
  return ⟨called,specialized.choices,bounds⟩

/-- Optimize every concrete Core body at its original checked PCs. Frame and
    target choices consume this result after the interprocedural facts close. -/
def run (graph : Checked) (root : String) (freshBanks := true) (policy : Loops.PolicyFile := {}) (options : Options := {})
    (ctx : EffectContext := {}) : Result Program := do
  let ⟨called,choices,bounds⟩ ← throughCalls graph root freshBanks options ctx
  let inputs := InputPlan.analyze called.graph
  let effects := EffectPlan.build called.graph inputs ctx
  let workers := (CallBounds.plan called.graph).map fun w =>
    (⟨w,Loops.discover w.proc⟩ : Sigma fun w : CallBounds.Worker => Loops.Info w.proc)
  let hasCalls := workers.length > 1
  let wordInputs := if workers.any (fun w => !w.2.regions.isEmpty || w.1.proc.code.any (fun
    | .step (.byteLoad _ _ (.lit _) l) .. => l.bytes > 1 || (hasCalls && options.accesses)
    | .step (.byteStore _ (.lit _) ..) .. => hasCalls && options.accesses
    | .step (.byteLoad _ _ _ l) .. | .step (.octetLoad _ _ _ l) .. => l.bytes > 1
    | .step (.call _ _ _ (_ :: _)) .. => options.accesses
    | _ => false))
    then Loops.Inputs.build called.graph root (some inputs) (Loops.Lanes.Helpers.wordOutputs? effects) else {}
  let demands := BitDemand.program called.graph root wordInputs.arguments
  let storage := Thunk.mk fun _ => Loops.Storage.prepare called.graph root effects bounds
  let byName := Thunk.mk fun _ => called.graph.proceduresByName
  let procedures := workers.map fun ⟨w,info⟩ =>
    plan called.graph byName inputs effects storage wordInputs demands w info (bounds.get! w.proc.decl.name) options
  let procedures := procedures.map fun w =>
    {w with callContext := choices[w.proc.decl.name]?}
  let procedures := if policy.isEmpty then procedures else procedures.map fun w =>
    let policy := policy.getD w.proc.decl.name {}
    {w with loops := {w.loops with policy}}
  return ⟨called,effects,inputs,procedures⟩

end Vive.Core.Optimizer
