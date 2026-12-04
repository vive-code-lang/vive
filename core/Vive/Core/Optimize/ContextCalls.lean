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

private structure Variant (input : CheckedProc) where
  group : Group
  worker : CheckedProc
  residual : Nat
  original : worker.decl = input.decl
  positions : Optimizer.SourcePC input.code worker.code
  source : worker.graph.From input.graph

/-- Private clone names can differ. The rest of the declaration, including
    the lexical name and every source row, comes from one input worker. -/
def HasSource (g : Checked) (q : CheckedProc) :=
  ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name}

def Indexed (g : Checked) (q : CheckedProc) :=
  ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name} ∧ Optimizer.SourcePC p.code q.code

def Traced (g : Checked) (q : CheckedProc) :=
  ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name} ∧ Optimizer.SourcePC p.code q.code ∧ q.graph.From p.graph

theorem Traced.indexed (given : Traced g q) : Indexed g q := by
  obtain ⟨p,mem,decl,pcs,_⟩ := given
  exact ⟨p,mem,decl,pcs⟩

private abbrev Sourced (g : Checked) := {q : CheckedProc // Traced g q}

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
    let arms := if parallel.contains p.decl.name then Parallel.workerCalls p else {}
    for h : pc in [:p.code.size] do
      let .step (.call name types args _) .. := p.code[pc] | continue
      if name == root then continue
      let some q := byName[name]? | continue
      unless q.decl.isPrivate && q.decl.nativeLeaf.isNone && !q.decl.cold && !parallel.contains name do continue
      let ordinary := !arms.contains pc
      let args := if ordinary && types.isEmpty then formals p q pc args else []
      let site := Site.mk p.decl.name pc
      let key := (name,args)
      let old := index[key]?
      let group : Group := ⟨args,site :: (old.map (·.sites)).getD [],serial,(old.map (·.count)).getD 0 + 1⟩
      index := index.insert key group
      serial := serial+1
  let mut grouped : Std.HashMap String (Array Group) := {}
  for ((name,_),g) in index.toList do grouped := grouped.alter name fun gs => some ((gs.getD #[]).push g)
  return grouped.map fun _ gs => (gs.qsort (fun a b => a.lastSite > b.lastSite)).toList

private def residual? (q : CheckedProc) (inputs : InputPlan) (group : Group) (original : Nat) : Option (Variant q) := do
  guard (!group.arguments.isEmpty)
  let seed : SSA.Environment := Std.HashMap.ofList (group.arguments.map fun (i,n) => (SSA.Value.input i,n))
  let facts ← Optimizer.WordPropagation.analyze q inputs seed
  let worker := facts.materialize inputs
  let cost := issued worker
  guard (cost < original)
  return ⟨group,worker,cost,facts.materialize_decl inputs,facts.materialize_sites inputs,facts.materialize_graph inputs⟩

/-- Price a private calling context by constant-propagating its actual SSA
    inputs and counting the reachable operations in the residual worker.
    Equal argument tuples share a body. With one context the original worker
    can specialize in place. Several contexts share one callee-wide allowance
    for additional instructions. Opaque calls retain the general body. -/
def prepare (g : Checked) (root : String) (inputs : InputPlan) : Plan := Id.run do
  if g.procs.length < 2 then return ⟨g,{}⟩
  let classes := groups g root
  let mut chosen : Std.HashMap String Choice := {}
  let mut replace : Std.HashMap String (Sourced g) := {}
  let mut redirect : Std.HashMap (String × Nat) String := {}
  let mut newWorkers : Array (Sourced g) := #[]
  let mut names := Std.HashSet.ofList (g.procs.map (·.decl.name))
  let mut work := g.procs.foldl (fun n p => n+p.code.size) 0
  for member : q in g.procs do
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
      let gain := fun (v : Variant q) => v.group.count*(original-v.residual)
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
        newWorkers := newWorkers.push ⟨worker,q,member,by simp [worker,v.original],v.positions,v.source⟩
        for site in v.group.sites do redirect := redirect.insert (site.caller,site.pc) target
      else replace := replace.insert name ⟨v.worker,q,member,by rw [v.original],v.positions,v.source⟩
      chosen := chosen.insert target ⟨name,v.group.arguments,count,original,v.residual⟩
      budget := budget-charge
  if chosen.isEmpty then return ⟨g,{}⟩
  let existing := g.procs.attach.map fun ⟨p,member⟩ => replace.getD p.decl.name ⟨p,p,member,rfl,.refl _,.self⟩
  let all := existing ++ newWorkers.toList
  let signatures := SSA.signatures (all.map (·.val.decl))
  let patched := Std.HashSet.ofList (redirect.toList.map (fun entry => entry.1.1))
  let procs := all.map fun source => Id.run do
    let p := source.val
    unless patched.contains p.decl.name do return p
    let changed := p.code.mapIdx fun i ins => match ins,redirect[(p.decl.name,i)]? with
      | .step (.call _ ty args win) yes no,some target => .step (.call target ty args win) yes no
      | _,_ => ins
    return {p with graph := SSA.build p.decl changed signatures (inputs.getD · [])}
  return ⟨{g with procs},chosen⟩

private def Retains (g : Checked) (p : Plan) := ∀ q ∈ p.graph.procs, Traced g q

private theorem preserve {g : Checked} {test : Prop} [Decidable test] {rest : Plan}
    (kept : Retains g rest) : Retains g (if test then ⟨g,{}⟩ else rest) := by
  split
  · exact fun q h => ⟨q,h,rfl,.refl _,.self⟩
  · exact kept

private theorem patch (s : Sourced g) {test : Prop} [Decidable test] (edits : Optimizer.SourcePC s.val.code code) :
    Traced g (if test then {s.val with graph := SSA.build s.val.decl code calls inputs} else s.val) := by
  split
  · obtain ⟨q,mem,src,prior,_⟩ := s.property
    exact ⟨q,mem,src,(prior.trans edits).trans (.built ..),.built _ _ _ _⟩
  · exact s.property

theorem traced (member : q ∈ (prepare g root inputs).graph.procs) : Traced g q := by
  suffices Retains g (prepare g root inputs) from this _ member
  unfold prepare
  apply preserve
  apply preserve
  intro w hit
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hit
  apply patch s
  apply Optimizer.SourcePC.map
  intro pc ins h
  split at h
  · cases h
  · rfl

theorem indexed (member : q ∈ (prepare g root inputs).graph.procs) : Indexed g q := (traced member).indexed

theorem source (member : q ∈ (prepare g root inputs).graph.procs) : HasSource g q := by
  obtain ⟨p,mem,src,_⟩ := indexed member
  exact ⟨p,mem,src⟩

end Vive.Core.ContextCalls
