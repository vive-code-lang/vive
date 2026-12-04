-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.BTree

open ViveProofs.Libraries.BTree

private def queries := "
import ../../std/btree_set.vive

proc lifetime in reserve:word ok = err =
  locals tree:BTreeMap<owner,owner> iter:BTreeIntoIter<owner,owner> pair:KeyValue<owner,owner> count:word view:ref<BTreeIntoIter<owner,owner>>
  call btree_init<owner,owner> tree reserve ?
  call btree_clear_reuse<owner,owner> tree else destroy
  call btree_clear<owner,owner> tree else destroy
  call btree_into_iter<owner,owner> tree iter else destroy
  ref.local view iter
  call btree_into_len<owner,owner> view count else bad_view
  drop view
  call btree_into_next<owner,owner> iter pair else finish
  drop pair
  call btree_into_next_back<owner,owner> iter pair else finish
  drop pair
  finish:
  call btree_into_reuse_empty<owner,owner> iter tree else release
  drop tree
  return ok
  release:
  call btree_into_release_empty<owner,owner> iter else drain
  return ok
  bad_view:
  drop view
  drain:
  call btree_into_drop<owner,owner> iter ?
  return ok
  destroy:
  drop tree
  return err
end

proc read in map:ref<BTreeMap<owner,owner>> set:ref<BTreeSet<owner>> needle:ref<owner> upper:ref<owner> strict:word back:word ok = err =
  locals pair:ref<KeyValue<owner,owner>> item:ref<owner> cursor:BTreeReadCursor<owner,owner>@map copy:BTreeReadCursor<owner,owner>@map range:BTreeRange<owner,owner>@map another:BTreeRange<owner,owner>@map
  call lifetime strict ?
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
  call btree_read_empty<owner,owner> map cursor ?
  drop cursor
  call btree_read_start<owner,owner> map back cursor ?
  drop cursor
  call btree_read_from<owner,owner> map needle strict back cursor ?
  call btree_read_try_clone<owner,owner> map cursor copy else dispose
  drop copy
  call btree_read_peek<owner,owner> map cursor pair else dispose
  drop pair
  call btree_read_next<owner,owner> map cursor pair else dispose
  drop pair
  drop cursor
  call btree_range_all<owner,owner> map range ?
  drop range
  call btree_range_from<owner,owner> map needle strict range ?
  drop range
  call btree_range_to<owner,owner> map needle strict range ?
  drop range
  call btree_range<owner,owner> map needle strict upper back range ?
  call btree_range_try_clone<owner,owner> map range another else close
  drop another
  call btree_range_next<owner,owner> map range pair else close
  drop pair
  call btree_range_next_back<owner,owner> map range pair else close
  drop pair
  drop range
  return ok
  close:
  drop range
  return err
  dispose:
  drop cursor
  return err
end
"

run_cmd
  let path ← IO.FS.realPath "../../core/bench/borrowed-tree/borrowed_map.vive"
  let files ← Vive.Source.load path [(path.toString,queries)]
  let proof ← IO.ofExcept (certify files "read")
  for op in family.ordinary :: family.supplied :: family.extra do
    unless proof.workers.any (·.decl.sourceName == op.name) do
      throwError "missing public ordered query {op.name}"
  let sel := proof.source.selected.graph
  let _ ← IO.ofExcept (Into.check proof.source.input.records sel)
  for op in Into.methods do
    unless sel.procs.any (·.decl.sourceName == op.name) do
      throwError "missing transfer operation {op.name}"
  let transfers := sel.procs.filter Into.applies
  IO.println s!"B-tree workers: {proof.workers.length} queries, {transfers.length} ownership and count"
