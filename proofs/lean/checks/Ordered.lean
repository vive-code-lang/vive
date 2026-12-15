-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.Authored.Certificate
import Vive.Source.Module
import ViveProofs.Libraries.Authored.Catalog.Ordered

open ViveProofs.Libraries Authored

private def methods (family : Resident.Family) :=
  (family.ordinary :: family.supplied :: family.extra).map (·.name)

run_cmd
  for (file, entry) in [("borrowed-tree/borrowed_map", "borrowed_map_run"),
      ("ordered/traversal", "set_trace")] do
    let files ← Vive.Source.load ("../../core/bench/" ++ file ++ ".vive")
    discard <| IO.ofExcept (BTree.certify files entry)
  let wanted : List String := methods BTree.family ++ methods BTree.Into.family
  let mut seen := []
  for path in ["../../core/std/btree.vive","../../core/std/btree_set.vive"] do
    let lib ← IO.ofExcept (discover (← Vive.Source.load path))
    let contracts := Catalog.Ordered.registry lib.checked.records
    let qs := (requests lib).filter fun r => wanted.contains r.proc.sourceName
    let inputs := qs.map fun r =>
      let types := if r.proc.sourceName == "btree_copy" then [Vive.Core.Ty.owner,.word] else r.types.map fun _ => .owner
      {r with types}
    for ans in batch lib inputs do
      let name := ans.1.proc.sourceName
      unless (assess contracts ans).verified do
        throwError "unable to certify the selected ordered method {name}"
      seen := name :: seen
  for name in wanted do
    unless seen.contains name do throwError "missing ordered library source {name}"
  IO.println s!"B-tree public contracts checked: {seen.length} original queries"
