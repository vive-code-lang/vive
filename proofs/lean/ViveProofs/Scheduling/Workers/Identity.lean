-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Identity
import ViveProofs.Scheduling.Workers.Source

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph
open Effects.Link (Published DistinctFunctions restored_distinct)
open Effects.Symbols (outputName)
open Scope.Windows (ParentRoot Target)

/-- The table entry is the original checked row under its resolved key. -/
theorem lookup (unique : DistinctFunctions m) (mem : f ∈ m.functions) : (index m)[f.decl.name.text]? = some f := by
  apply unique.table (read := fun s : Index => s[f.decl.name.text]?) (take := fun tbl y => tbl.insert y.decl.name.text y) mem
  · intro s; simp
  · intro s y apart; simp [Std.HashMap.getElem?_insert,apart]

theorem restored_index (load : ModuleGraph.restore c docs = .ok g) (ok : Frontend.admit g provider opts = .ok front)
    (pub : Published g provider opts u d src front.checked row fn) :
    (index front.checked)[outputName g u d]? = some row := by
  rw [←pub.name]
  exact lookup (restored_distinct load ok) pub.member

/-- The worker's formals, result and effect authority are attached
    to the checked function. Its body permissions apply to the
    original lexical statement tree. -/
structure SourcePolicy (m : CheckedModule) (row : CheckedFunction) (edit : Bool) (xs : Array Stmt) : Prop where
  valid : ValidWorker m.types row edit
  pure : ¬Effects.NeedsSpawn m row.decl.name.text
  body : Body m.types row (if edit then .editable else .readonly) xs
  scopes : ¬Effects.Generation.InBlock xs

theorem SourcePolicy.store (policy : SourcePolicy m row edit xs) (hit : Occurs xs (.store root i v)) :
    edit = true ∧ ParentRoot row root := by
  obtain ⟨access,parent⟩ := policy.body.store hit
  cases edit <;> simp_all

theorem SourcePolicy.same_store (policy : SourcePolicy m row edit xs) (one : Occurs xs (.store a i v))
    (two : Occurs xs (.store b j w)) : Scope.Windows.Identical row a b := by
  obtain ⟨rfl,left⟩ := policy.store one
  exact policy.valid.roots left (policy.store two).2

theorem Safe.source (safe : Safe m (outputName g u d,edit)) (names : DistinctFunctions m)
    (pub : Published g provider opts u d f m row fn) (src : f.body = .statements xs) :
    SourcePolicy m row edit xs := by
  rw [←pub.name] at safe
  have found := lookup names pub.member
  obtain ⟨actual,hit,policy⟩ := safe.1
  cases Option.some.inj (found.symm.trans hit)
  obtain ⟨ys,body,units,_,pair⟩ := source_body pub src
  refine ⟨policy,safe.2,?_,fun task => safe.no_scope found body (pair.scope.mp task)⟩
  exact (Source.body pair (Effects.Link.engine_sites _ _ _)).mpr (policy.body body)

theorem Authorized.target (auth : Authorized m row plan edit) (hit : w ∈ plan.workers)
    (name : Target row w.call proc) : SafeFrom m (proc,edit) := by
  obtain ⟨key,eq,ok⟩ := auth.workers w hit
  cases CallTarget.procedure.inj (Option.some.inj (name.symm.trans eq))
  exact ok

/-- Every reachable non-template helper with an authored statement
    body satisfies the worker policy on that original body. This
    includes the launched worker itself by the empty path. -/
theorem restored_helper (load : ModuleGraph.restore c docs = .ok g) (ok : Frontend.admit g provider opts = .ok front)
    (ordinary : front.operations = none) (member : u ∈ g.modules) (mem : d ∈ u.parsed.declarations)
    (value : d.value = .function src) (closed : src.typeParameters.isEmpty) (body : src.body = .statements xs)
    (safe : SafeFrom front.checked root) (via : Chain (index front.checked) root (outputName g u d,edit)) :
    ∃ row fn, Published g provider opts u d src front.checked row fn ∧ (index front.checked)[outputName g u d]? = some row ∧
      SourcePolicy front.checked row edit xs := by
  obtain ⟨row,fn,pub,_⟩ := (Effects.Link.restored_graph_names load).effects ok ordinary member mem value closed
  exact ⟨row,fn,pub,restored_index load ok pub,(safe _ via).source (restored_distinct load ok) pub body⟩

end ViveProofs.Scheduling.Workers
