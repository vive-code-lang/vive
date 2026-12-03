-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.Resident

open ViveProofs.Libraries.Resident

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
