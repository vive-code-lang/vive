-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.CallPlacement
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.ContextCalls

abbrev Arguments := List (Nat × UInt64)

structure Choice where
  source : String
  arguments : Arguments
  sites : Nat
  originalWork : Nat
  residualWork : Nat
  inlineSite : Bool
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
  let mut index : Std.HashMap String (List Group) := {}
  for p in g.procs do
    for h : pc in [:p.code.size] do
      let .step (.call name types args windows) .. := p.code[pc] | continue
      if name == root then continue
      let some q := byName[name]? | continue
      unless q.decl.isPrivate && q.decl.foreignSymbol.isNone && !q.decl.cold do continue
      let args := if types.isEmpty && windows.isEmpty then formals p q pc args else []
      let site := Site.mk p.decl.name pc
      let entries := index.getD name []
      let seen := entries.find? (·.arguments == args)
      let group := {arguments := args,sites := site :: (seen.map (·.sites)).getD [] : Group}
      index := index.insert name (group :: entries.filter (·.arguments != args))
  return index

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
  if g.procs.length < 2 || g.procs.any (fun p => p.code.any fun i => i matches .step .joinStart ..) then
    return ⟨g,{}⟩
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
      let gain := fun (v : Variant) => v.group.sites.length*(original-v.residual)
      gain a * b.residual > gain b * a.residual
    let mut budget := original
    for v in ranked do
      let count := v.group.sites.length
      let shared := entries.length == 1
      -- Outlining an additional body consumes its full residual. Inlining at
      -- a single use also saves that site's call and return instructions.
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
      let leaf := !v.worker.code.any fun i => i matches .step (.call ..) ..
      let inlineSite := leaf && count == 1 && v.residual ≤ original-v.residual+2
      chosen := chosen.insert target ⟨name,v.group.arguments,count,original,v.residual,inlineSite⟩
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

def hints (choices : Std.HashMap String Choice) (p : CheckedProc) : List Nat :=
  p.code.toList.zipIdx.filterMap fun (ins,pc) => do
    let .step (.call name ..) .. := ins | none
    guard ((choices[name]?).any (·.inlineSite))
    return pc

end Vive.Core.ContextCalls
