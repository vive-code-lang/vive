-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.Loops.Pricing
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Parallel.Site

namespace Vive.Core.ContextCalls

abbrev Arguments := List (Nat × UInt64)

structure Choice where
  source : String
  arguments : Arguments
  sites : Nat
  originalWork : Nat
  residualWork : Nat
  deriving Inhabited, Repr

structure Plan where
  graph : Checked
  choices : Std.HashMap String Choice := {}

private structure Site where
  caller : String
  pc : Nat

private structure Group where
  arguments : Arguments
  sites : List Site
  lastSite : Nat
  count : Nat

private structure Variant where
  group : Group
  worker : CheckedProc
  residual : Nat

private def issued (p : CheckedProc) : Nat :=
  (p.reachable.toOption.getD []).foldl (fun n (ins,_) => n + match ins with
    | .step op yes no => max 1 (Loops.Work.operation op (yes != no && op.canTakeFailure)).units
    | _ => 1) 0

private def formals (p q : CheckedProc) (pc : Nat) (actuals : List Nat) : Arguments :=
  (q.decl.args.zip actuals).zipIdx.filterMap fun ((s,i),formal) => do
    guard (s.ty == .word && s.live)
    let n ← match p.graph.valueAt? pc i with
      | some (.literal k) => some k
      | _ => ScalarInputs.wordActual? p i
    return (formal,n)

private def groups (g : Checked) (root : String) : Std.HashMap String (List Group) := Id.run do
  let byName := g.proceduresByName
  let parallel := Std.HashSet.ofList ((g.procs.filter Parallel.hasGate).map (·.decl.name))
  let mut index : Std.HashMap (String × Arguments) Group := {}
  let mut serial := 0
  for p in g.procs do
    -- Both dispatch outcomes must keep the same right-hand worker. Its
    -- ordinary callers can still select their own specialized workers.
    let arms := (Parallel.gates p).foldlM (m := Option) (init := ({} : Std.HashSet Nat)) fun pcs gate => do
      let site ← (Parallel.site p gate).toOption
      return ((pcs.insert site.leftPC).insert site.rightYes).insert site.rightNo
    for h : pc in [:p.code.size] do
      let .step (.call name types args windows) .. := p.code[pc] | continue
      if name == root then continue
      let some q := byName[name]? | continue
      unless q.decl.isPrivate && q.decl.nativeLeaf.isNone && !q.decl.cold && !parallel.contains name do continue
      let ordinary := arms.any (!·.contains pc)
      let args := if ordinary && types.isEmpty && windows.isEmpty then formals p q pc args else []
      let site := Site.mk p.decl.name pc
      let key := (name,args)
      let old := index[key]?
      let group : Group := ⟨args,site :: (old.map (·.sites)).getD [],serial,(old.map (·.count)).getD 0 + 1⟩
      index := index.insert key group
      serial := serial+1
  let mut grouped : Std.HashMap String (Array Group) := {}
  for ((name,_),g) in index.toList do grouped := grouped.alter name fun gs => some ((gs.getD #[]).push g)
  return grouped.map fun _ gs => (gs.qsort (fun a b => a.lastSite > b.lastSite)).toList

private def residual? (q : CheckedProc) (inputs : InputPlan) (group : Group) (original : Nat) : Option Variant := do
  guard (!group.arguments.isEmpty)
  let seed : SSA.Environment := Std.HashMap.ofList (group.arguments.map fun (i,n) => (SSA.Value.input i,n))
  let facts ← Optimizer.WordPropagation.analyze q inputs seed
  let worker := facts.materialize inputs
  let cost := issued worker
  guard (cost < original)
  return ⟨group,worker,cost⟩

/-- Price a private calling context by constant-propagating its actual SSA
    inputs and counting the reachable operations in the residual worker.
    Equal argument tuples share a body. With one context the original worker
    can specialize in place. Several contexts share one callee-wide allowance
    for additional instructions. Opaque calls retain the general body. -/
def prepare (g : Checked) (root : String) (inputs : InputPlan) : Plan := Id.run do
  if g.procs.length < 2 then return ⟨g,{}⟩
  let classes := groups g root
  let mut chosen : Std.HashMap String Choice := {}
  let mut replace : Std.HashMap String CheckedProc := {}
  let mut redirect : Std.HashMap (String × Nat) String := {}
  let mut newWorkers := #[]
  let mut names := Std.HashSet.ofList (g.procs.map (·.decl.name))
  let mut work := g.procs.foldl (fun n p => n+p.code.size) 0
  for q in g.procs do
    let name := q.decl.name
    let some entries := classes[name]? | continue
    unless entries.any (!·.arguments.isEmpty) do continue
    let original := issued q
    let mut variants := #[]
    for group in entries do
      if group.arguments.isEmpty then continue
      if q.code.size > work then break
      work := work - q.code.size
      if let some v := residual? q inputs group original then variants := variants.push v
    let ranked := variants.qsort fun a b =>
      let gain := fun (v : Variant) => v.group.count*(original-v.residual)
      gain a * b.residual > gain b * a.residual
    let mut budget := original
    for v in ranked do
      let count := v.group.count
      let shared := entries.length == 1
      -- An additional specialized body consumes its full residual.
      let charge := if shared then 0 else v.residual
      if charge > budget then continue
      let mut target := name
      if !shared then
        target := name ++ "_context_" ++ toString newWorkers.size
        while names.contains target do target := target ++ "_"
        names := names.insert target
        let worker := {v.worker with decl := {v.worker.decl with name := target}}
        newWorkers := newWorkers.push worker
        for site in v.group.sites do redirect := redirect.insert (site.caller,site.pc) target
      else replace := replace.insert name v.worker
      chosen := chosen.insert target ⟨name,v.group.arguments,count,original,v.residual⟩
      budget := budget-charge
  if chosen.isEmpty then return ⟨g,{}⟩
  let all := (g.procs.map fun p => replace.getD p.decl.name p) ++ newWorkers.toList
  let signatures := SSA.signatures (all.map (·.decl))
  let patched := Std.HashSet.ofList (redirect.toList.map (fun entry => entry.1.1))
  let procs := all.map fun p => Id.run do
    unless patched.contains p.decl.name do return p
    let changed := p.code.mapIdx fun i ins => match ins,redirect[(p.decl.name,i)]? with
      | .step (.call _ ty args win) yes no,some target => .step (.call target ty args win) yes no
      | _,_ => ins
    return {p with graph := SSA.build p.decl changed signatures (inputs.getD · [])}
  return ⟨{g with procs},chosen⟩

end Vive.Core.ContextCalls
