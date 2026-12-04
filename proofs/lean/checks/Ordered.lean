-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.BTree

open ViveProofs.Libraries.BTree

private def queries := "
import ../../std/btree_set.vive

proc read in map:ref<BTreeMap<owner,owner>> set:ref<BTreeSet<owner>> needle:ref<owner> strict:word back:word ok = err =
  locals pair:ref<KeyValue<owner,owner>> item:ref<owner>
  call btree_get_key_value<owner,owner> map needle pair ?
  drop pair
  call btree_get<owner,owner> map needle item ?
  drop item
  call btree_set_get<owner> set needle item ?
  drop item
  call btree_bound<owner,owner> map needle strict back pair ?
  drop pair
  call btree_set_bound<owner> set needle strict back item ?
  drop item
  call btree_first_key_value<owner,owner> map pair ?
  drop pair
  call btree_last_key_value<owner,owner> map pair ?
  drop pair
  call btree_set_first<owner> set item ?
  drop item
  call btree_set_last<owner> set item ?
  drop item
  return ok
end
"

run_cmd
  let path ← IO.FS.realPath "../../core/bench/borrowed-tree/borrowed_map.vive"
  let files ← Vive.Source.load path [(path.toString,queries)]
  let proof ← IO.ofExcept (certify files "read")
  for op in family.ordinary :: family.supplied :: family.extra do
    unless proof.workers.any (·.decl.sourceName == op.name) do
      throwError "missing public ordered query {op.name}"
  IO.println s!"Borrowed B-tree queries: {proof.workers.length} workers"
