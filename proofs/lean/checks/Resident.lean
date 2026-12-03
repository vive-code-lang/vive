-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.Resident

open ViveProofs.Libraries.Resident

private def host (source : Vive.Core.Checked) (root : String) (rank : Bool) : IO Unit := do
  let (p,_) ← IO.ofExcept (source.prepareRoots root)
  let rs := source.records
  let name := if rank then Select.policyName else Unstable.policyName
  let some q := p.procs.find? (·.decl.sourceName == name)
    | throw (IO.userError s!"{root}: missing {name}")
  let index := if rank then do
      let worker ← Select.policy? p q
      let choice ← worker.directional? rs
      some choice.idx
    else do
      let worker ← Unstable.policy? p q
      let choice ← worker.directional? rs
      some choice.idx
  unless index == some 0 do
    throw (IO.userError s!"{root}: expected comparison in the direction selected by HostOrder.reverse")

run_cmd
  let files ← Vive.Source.load "../../core/bench/slice-bound-sort/owners.vive"
  let g ← IO.ofExcept (Select.certify files "natural_residents")
  let natural := g.workers.filter (·.decl.sourceName == Select.naturalName)
  let policy := g.workers.filter (·.decl.sourceName == Select.policyName)
  if natural.isEmpty || policy.length < 2 then
    throwError "expected natural and supplied-policy rank workers for SortResident"
  for q in natural do
    let some worker := Select.natural? g.source.input.records g.source.selected.graph q
      | throwError "missing natural rank worker"
    unless worker.implementation.plan = .field 0 (.atom .word) .empty do
      throwError "expected ordering by resident rank"
  IO.println s!"Resident rank selection: {natural.length} natural and {policy.length} policy workers"
  let graph := g.source.selected.graph
  let _ ← IO.ofExcept (Unstable.check g.source.input.records graph)
  let natural := graph.procs.filter (·.decl.sourceName == Unstable.naturalName)
  let policy := graph.procs.filter (·.decl.sourceName == Unstable.policyName)
  if natural.isEmpty || policy.length < 2 then
    throwError "expected natural and supplied-policy sort workers for SortResident"
  IO.println s!"Resident in-place sorting: {natural.length} natural and {policy.length} policy workers"
  let applies := graph.procs.filter (·.decl.sourceName == "stable_apply")
  unless !applies.isEmpty && applies.all (fun q => (Stable.Apply.inspect graph q).isSome) do
    throwError "expected an applicable permutation worker for SortResident"
  IO.println s!"Stable plan application: {applies.length} resident workers"
  let planners := graph.procs.filter (·.decl.sourceName == "stable_index_plan")
  unless !planners.isEmpty && planners.all (fun q => (Stable.IndexPlan.inspect graph q).isSome) do
    throwError "expected stable index merge workers for SortResident"
  IO.println s!"Stable index planning: {planners.length} resident workers"
  let runs := graph.procs.filter (·.decl.sourceName == "stable_run_end")
  unless !runs.isEmpty && runs.all (fun q => (Stable.RunEnd.inspect graph q).isSome) do
    throwError "expected natural run scans for SortResident"
  let indices := graph.procs.filter (·.decl.sourceName == "stable_run_indices")
  unless !indices.isEmpty && indices.all (fun q => (Vive.Core.Reference.Library.body? q Stable.RunIndices.code 6).isSome) do
    throwError "expected natural run index initialization for SortResident"
  IO.println s!"Stable natural runs: {runs.length} scans, {indices.length} initializers"
  let fallback := graph.procs.filter (·.decl.sourceName == "stable_in_place")
  unless !fallback.isEmpty && fallback.all (fun q => (Stable.InPlace.inspect graph q).isSome) do
    throwError "expected in-place stable merge workers for SortResident"
  IO.println s!"Stable in-place fallback: {fallback.length} workers"
  let scope ← Vive.Compiler.load "../../core/bench/slice-bound-sort/host.vive"
  host scope "words_select_child" true
  host scope "words_sort_child" false
  IO.println "Resident host order: both direction-dependent workers verified"
