-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.Native.Prepare
import Vive.Core.Optimize.Elision.Retention
import Lean.Data.Json

namespace Vive.Core.Native.Bounds

/-- Resolve each call once using the module's own worker positions. -/
def callFits (p : Array CheckedProc) (names : Std.HashMap String Nat) : Instr → Bool
  | .step (.call name _ args _) .. => (names[name]?.bind (p[·]?)).any (·.decl.args.length == args.length)
  | _ => true

def linked (l : Lowering) :=
  let ps := l.graph.procs.toArray
  Analysis.Indexed.all l.graph.procs fun i q =>
    l.procedureIds[q.decl.name]? == some i && (q.decl.nativeLeaf.isNone || q.code.isEmpty) && q.code.all (callFits ps l.procedureIds)

def localBodies (p : Checked) := p.procs.all (·.decl.nativeLeaf.isNone)
def ordinaryInputs (p : Checked) := p.procs.all (fun q => q.decl.args.all (!·.sharedReferenceInput))

private instance : Lean.ToJson ReturnBounds.Fact where
  toJson f := Lean.Json.mkObj [("view",Lean.toJson f.view),("index",Lean.toJson f.index),("width",Lean.toJson f.width)]

/-- Zero-based formal positions. A foreign adapter stages vacant outputs
    and can preserve live inputs separately from any linked return facts. -/
structure ProviderContract where
  name : String
  symbol : Option String
  retained : List Nat
  success : ReturnBounds.Row
  refusal : ReturnBounds.Row
  byValue : Bool
  deriving Lean.ToJson

def contract (d : Proc) (inputs : InputPlan) (returns : ReturnBounds.Calls) : ProviderContract :=
  let symbol := match d.nativeLeaf with | some (.linked q) => some q.symbol | _ => d.foreignSymbol
  let retained := inputs.getD d.name []
  let yes := returns d.name true
  let no := returns d.name false
  let abi := d.callback.isNone && !(d.nativeLeaf matches some (.linked _)) &&
    yes.isEmpty && no.isEmpty && retained.all (fun i => (d.args[i]?).any fun a =>
      a.live && d.liveOnExit true a && d.liveOnExit false a)
  ⟨d.name,symbol,retained,yes,no,abi⟩

structure Report where
  sourceTables : Bool
  providerTables : Bool
  ordinary : Nat
  guarded : Nat
  full : Nat
  checked : Nat
  producers : List (String × Nat)
  providers : List ProviderContract
  deriving Lean.ToJson

/-- Counts refer to source PCs before adding specialized copies. A guarded
    or full-only PC is counted once, separately from the ordinary sites. -/
def inspect (l : Lowering) : Report :=
  let counts := l.workerFrames.foldl (init := ({} : Std.TreeMap String Nat)) fun rows w =>
    Analysis.Indexed.foldlArray w.proc.code rows fun rows pc op =>
      if (Optimizer.Access.atInstr op).isNone then rows else
      let key := (w.bounds[pc]?.getD .unknown).producer
      rows.insert key (rows.getD key 0 + 1)
  let guarded := counts.getD Optimizer.BoundsAt.guardedRange.producer 0
  let full := counts.getD Optimizer.BoundsAt.fullStore.producer 0
  let checked := counts.getD Optimizer.BoundsAt.unknown.producer 0
  let ordinary := counts.toList.foldl (fun n (_,k) => n+k) 0 - (guarded + full + checked)
  let inputs := InputPlan.analyze l.graph
  let links := linked l
  let held := InputPlan.retention l.graph inputs
  let sourceTables := links && localBodies l.graph && (ordinaryInputs l.graph || held)
  let providers := l.graph.procs.filterMap fun q => q.decl.nativeLeaf.map fun _ => contract q.decl inputs l.effects.returned
  { sourceTables, providerTables := links && held, ordinary, guarded, full, checked, producers := counts.toList, providers }

end Vive.Core.Native.Bounds
