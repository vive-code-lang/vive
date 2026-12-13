-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Libraries.Slices.Inventory

open ViveProofs.Libraries.Slices

run_cmd
  let cases := [
    ("slices/trace.vive",["trace","splits"]),
    ("borrow-origins/slices.vive",["choose_window"]),
    ("slice-match/probe.vive",["match_trace","ticket_order"]),
    ("slice-match/workload.vive",["match_word"]),
    ("../std/tests/collections/slice_keys.vive",["main"]),
    ("utf8-mutate/word_equal.vive",["word_equal"]),
    ("vector-dedup-by/trace.vive",["dedup_trace"])]
  let modules : List Module := [.slices,.matching,.comparing,.search]
  let mut verified := []
  let mut names := []
  for (path,roots) in cases do
    let files ← Vive.Source.load ("../../core/bench/" ++ path)
    for root in roots do
      let spec ← IO.ofExcept (certify files root)
      if spec.inventory.isEmpty then throwError "{root}: expected a shared slice operation"
      for library in modules do
        if verified.contains library then continue
        let origin ← IO.FS.realPath ("../../core/std/" ++ library.file)
        if (inventory? library spec origin.toString).isSome then verified := library :: verified
      names := names ++ spec.inventory.map (·.decl.sourceName)
  let path ← IO.FS.realPath "../../core/bench/slices/trace.vive"
  -- Reuse the length slot instead of introducing a second temporary.
  for offset in ([1,2] : List Nat) do
    let source := s!"pub fn slice_last(data:word[]) -> item:&word@data
  n := data.len
  n -%= {offset}
  return &data[n]"
    let files ← Vive.Source.load path [(path.toString,source)]
    let scope ← IO.ofExcept (Vive.Compiler.fromFiles files)
    let (graph,_) ← IO.ofExcept (scope.prepareRoots "slice_last")
    unless (check scope.records graph).isOk == (offset == 1) do
      throwError "unexpected last-element proof for offset {offset}"
  let upper := "import std.slice_search (slice_upper_bound)
pub proc upper in data:slice<owner> needle:ref<owner> pos?:word ok = pos err =
  call slice_upper_bound<owner> data needle pos ?
  return ok
end"
  let files ← Vive.Source.load path [(path.toString,upper)]
  let spec ← IO.ofExcept (certify files "upper")
  names := names ++ spec.inventory.map (·.decl.sourceName)
  for library in modules do
    unless verified.contains library do throwError "public inventory differs in {library.file}"
  for op in Routine.all do
    unless names.contains op.name do throwError "missing shared slice operation {op.name}"
  IO.println s!"Shared slices: {names.length} verified workers for {Routine.all.length} operations"
