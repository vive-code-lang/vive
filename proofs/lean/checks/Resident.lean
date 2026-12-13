-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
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
  let _ ← IO.ofExcept (Stable.check g.source.input.records graph)
  let natural := graph.procs.filter (·.decl.sourceName == Stable.naturalName)
  let policy := graph.procs.filter (·.decl.sourceName == Stable.policyName)
  if natural.isEmpty || policy.length < 2 then
    throwError "expected natural and supplied-policy stable sort workers for SortResident"
  IO.println s!"Stable resident sort: {natural.length} natural and {policy.length} policy workers"
  let _ ← IO.ofExcept (KeySort.check g.source.input.records graph)
  let files ← Vive.Source.load "../../core/bench/algorithms/stable.vive"
  let verification ← IO.ofExcept (KeySort.certify files "stable_run")
  unless verification.workers.any (·.decl.sourceName == KeySort.Operation.sort.name) do
    throwError "expected key-value vector sort in stable_run"
  IO.println s!"Vector key order: {verification.workers.length} workers in stable_run"
  let _ ← IO.ofExcept (Cached.check g.source.input.records graph)
  for mode in [false,true] do
    unless graph.procs.any (·.decl.sourceName == Cached.name mode) do
      throwError "expected {Cached.name mode} specialization in natural_residents"
  IO.println "Resident cached keys: both projection and settlement workers verified"
  let words ← Vive.Source.load "../../core/bench/slice-bound-sort/cached_word_settlement.vive"
  let plan ← IO.ofExcept (Cached.certify words "settled_words")
  unless plan.workers.any (·.decl.sourceName == Cached.name true) do
    throwError "missing word-key settlement worker"
  let path ← IO.FS.realPath "../../core/bench/slice-bound-sort/cached_wide.vive"
  let code := "import std.slice_stable_by (slice_sort_by_cached_word_key)\n" ++
    (← IO.FS.readFile path).replace "slice_sort_by_cached_key<WideOrder,WideRow,word>"
      "slice_sort_by_cached_word_key<WideOrder,WideRow>"
  let wide ← Vive.Source.load path [(path.toString,code)]
  let sort ← IO.ofExcept (Cached.certify wide "wide_rows")
  unless sort.workers.any (·.decl.sourceName == Cached.Forward.name) do
    throwError "missing specialized word-key forwarder"
  IO.println "Resident word keys: two-run and radix planners verified with and without settlement"
  let scope ← Vive.Compiler.load "../../core/bench/slice-bound-sort/host.vive"
  let (cached,_) ← IO.ofExcept (scope.prepareRoots "words_cached_child")
  let _ ← IO.ofExcept (Cached.check scope.records cached)
  unless cached.procs.any (·.decl.sourceName == Cached.name false) do
    throwError "missing projection with a total host method"
  host scope "words_select_child" true
  host scope "words_sort_child" false
  IO.println "Resident host order: both direction-dependent workers verified"
