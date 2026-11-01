-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frame.WordGraph
import Vive.Values.KeyLower.SourceGraph
import Vive.Optimize.Plan
import Vive.Optimize.SilentReturns
import Vive.Optimize.LoopVersion
import Vive.Optimize.RangeVersion

namespace Vive.Values.Native.WordFlow

open Vive.Optimize

inductive Guard where
  | iteration (guard : LoopVersion.Guard)
  | entry (guard : RangeVersion.Guard)

structure Version where
  header : Nat
  region : LoopVersion.Region
  guard : Guard
  unchecked : Nat → Bool

structure Facts where
  bounded : Array Bool := #[]
  saved : Nat → Bool := fun _ => true
  version : Option Version := none

abbrev Plans := Std.HashMap String Facts

private def version (p : Reach.Procedure) : Option Version :=
  let admits := fun (elides : Nat → Constants.Statement → Bool) pc => (p.code[pc]?).join.any (elides pc)
  (LoopVersion.select p).map (fun v => ⟨v.header,v.body,.iteration v.guard,admits v.elides⟩) <|>
  (RangeVersion.select p).map (fun v => ⟨v.region.first,v.region,.entry v.guard,admits v.elides⟩)

private def dataOp : System.Op → Op
  | .set dst a => .set dst a
  | .ctz dst a => .countZeros .low dst a
  | .bin f dst a b => .bin f dst a b
  | .test f a b => .cmp f a b
  | .move src dst => .move src dst
  | .release i => .drop i
  | .allocate dst n => .alloc dst n
  | .grow i n => .reserve i n
  | .load dst i n => .load dst i n
  | .store i n a => .store i n a
  | op => .bank op

/-- Keep the worker calls inside a join at their checked PCs. Only their
    continuations change when both outcomes have the same proved successor. -/
private def worker (q : CheckedProc) (flow : Reach.Procedure) : Result CheckedProc := do
  let mut code := Array.replicate q.code.size (.ret false : Instr)
  for pc in [:q.code.size] do
    let some ins := flow.code[pc]! | continue
    match ins with
    | .ret ok => code := code.set! pc (.ret ok)
    | .jump dst => code := code.set! pc (.jump dst)
    | .branch a b => code := code.set! pc (.step .choice a b)
    | .prim (.inl (.system op)) a b => code := code.set! pc (.step (dataOp op) a b)
    | .prim op a b => code := code.set! pc (.step (.protocol op) a b)
    | .call _ _ a b =>
      let .step op .. := q.code[pc]! | throw "expected a checked call"
      code := code.set! pc (.step op a b)
    | .tail _ => code := code.set! pc q.code[pc]!
    | .fork _ _ _ yes no =>
      let s ← Parallel.site q pc
      code := code.set! pc q.code[pc]!
      code := code.set! s.leftPC q.code[s.leftPC]!
      for (at_,a,b) in [(s.rightYes,yes,no),(s.rightNo,no,no)] do
        let .step op .. := q.code[at_]! | throw "expected a joined worker call"
        code := code.set! at_ (.step op a b)
  return {q with code}

/-- Procedure-local facts apply to each representable frame. A closed graph
    also admits interprocedural saved-word and fork-outcome propagation. -/
def lower (graph : Checked) (root : String) (freshBanks : Bool) : Result (Checked × Plans) := do
  let views := Frame.WordGraph.views graph
  let (kept, saved) ← match views.mapM id with
    | some closed => do
      let program := closed.map Frame.WordGraph.View.analysis
      let id := graph.procs.findIdx fun q => q.decl.name == root
      if freshBanks then Optimize.nativePlan program id (SilentReturns.entries (Language.erase program))
      else pure (← Reach.plan program id, Scratch.Plan.all)
    | none => pure (views.zipIdx.filterMap fun (v,id) => v.map (fun q => Reach.compileProcedure id q.analysis), .all)
  let mut replacements : Std.HashMap String CheckedProc := {}
  let mut facts : Plans := {}
  let table := graph.procs.toArray
  for p in kept do
    let q ← worker table[p.id]! p
    replacements := replacements.insert q.decl.name q
    facts := facts.insert q.decl.name {bounded := p.bounded, saved := saved.mayHold p.id, version := version p}
  if views.all Option.isSome then
    return ({graph with procs := kept.map fun p => replacements.get! table[p.id]!.decl.name}, facts)
  if kept.isEmpty then return (graph, facts)
  let graph := {graph with procs := graph.procs.map fun q => replacements.getD q.decl.name q}
  let reachable := Std.HashSet.ofList ((← KeyLower.instances graph root).map (·.name))
  return ({graph with procs := graph.procs.filter fun q => reachable.contains q.decl.name}, facts)

end Vive.Values.Native.WordFlow
