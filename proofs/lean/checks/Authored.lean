-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Libraries.Authored
import ViveProofs.Libraries.Resident.Cached.Capture

open ViveProofs.Libraries.Authored

private def libraries : List String :=
  ["byte_io", "byte_copy", "byte_plane", "vector_transfer", "vector_resize", "sequence_resize", "fixed_rows",
   "deque_storage", "deque_into_iter", "deque_iter_mut", "deque_mut_slices",
   "slice_split_predicate", "slice_search_by", "binary16", "bfloat16", "bfloat16_bits",
   "ieee_order", "int_float", "float_int", "slice_join", "vector_extend_within", "slice_clone",
   "compaction", "vector_retain", "slice_fill", "utf16_unit", "utf8_scalar", "byte_buffer",
   "slice_chunk_by", "slice_split_inclusive", "slice_match", "slice_compare", "slice_search",
   "structural_keys", "slice_natural_order", "stable_sort"]

private def checkLibrary (family : String) : IO Unit := do
  let src ← Vive.Source.load ("../../core/std/"++family++".vive")
  let lib ← IO.ofExcept (discover src)
  let requests := Requests.withTypes lib fun e =>
    let name := e.val.proc.sourceName
    if name.startsWith "resize_clone_" then [Vive.Core.Ty.buf .owner,.owner] else
      let ty := if ["vector_extend_copy_within","slice_join_copy"].contains name then Vive.Core.Ty.word else .owner
      e.val.proc.params.map (fun _ => ty)
  discard <| IO.ofExcept (certifyModule lib requests)

run_cmd
  let jobs ← libraries.mapM fun family => IO.asTask (checkLibrary family)
  let src ← Vive.Source.load "../../core/std/sparse_clear.vive"
  let lib ← IO.ofExcept (discover src)
  let req ← IO.ofExcept (lib.query "sparse_clear" [.owner])
  let cert ← IO.ofExcept (Catalog.sparse.certify req)
  IO.println s!"sparse_clear<owner>: {cert.proof.cost.rate} instructions per live value"

  let src ← Vive.Source.load "../../core/std/byte_scans.vive"
  let lib ← IO.ofExcept (discover src)
  let scans ← IO.ofExcept (certifyModule lib)
  for row in scans.rows do
    let name := row.1.1.authored.val.proc.sourceName
    if let some cost := row.2.certificate.cost? then
      IO.println s!"{name}: {cost.rate} instructions per byte"

  let src ← Vive.Source.load "../../core/std/utf8_core.vive"
  let lib ← IO.ofExcept (discover src)
  let req ← IO.ofExcept (lib.query "utf8_validate")
  let cert ← IO.ofExcept (Catalog.utf8.certify req)
  IO.println s!"utf8_validate: {cert.proof.cost.rate} instructions per byte"

  let lib ← IO.ofExcept (discover (← Vive.Source.load "../../core/std/slice_natural_order.vive"))
  let req ← IO.ofExcept (lib.query "slice_sort_unstable" [.word])
  let worker ← IO.ofExcept (select req)
  discard <| IO.ofExcept (Instances.certify worker)

  let src ← Vive.Source.load "../../core/std/owned_vector.vive"
  let lib ← IO.ofExcept (discover src)
  for name in ["vector_extend_bytes","vector_extend_bytes_reserved","vector_write_bytes_reserved"] do
    let req ← IO.ofExcept (lib.query name)
    let some model := chooseRule lib.rules req | throwError "missing model for {name}"
    discard <| IO.ofExcept (model.certify req)
  let pair := Vive.Core.Ty.array 2 .octet
  for (name,ty) in [("vector_init",Vive.Core.Ty.word),("vector_get",.word),("vector_clear",.owner),
                    ("vector_drop",.owner),("vector_push",.owner),("vector_insert",.owner),
                    ("vector_push_reserved",.owner),("vector_insert_reserved",.owner),
                    ("vector_pop",.owner),("vector_remove",.owner),
                    ("vector_swap",.owner),("vector_swap_remove",.owner),
                    ("vector_extend",pair),("vector_assign",pair),
                    ("vector_push_slice",pair),("vector_write_reserved",pair),
                    ("vector_fill_reserved",.word),("vector_fill_reserved",pair)] do
    let req ← IO.ofExcept (lib.query name [ty])
    let some model := chooseRule lib.rules req | throwError "missing model for {name}"
    discard <| IO.ofExcept (model.certify req)

  let deque ← IO.ofExcept (discover (← Vive.Source.load "../../core/std/owned_deque.vive"))
  discard <| IO.ofExcept (DequeTransfer.certify deque .owner)
  for (name,ty) in [("deque_clear",Vive.Core.Ty.owner),
                    ("deque_make_contiguous",.owner),
                    ("deque_rotate_left",.owner),("deque_rotate_right",.owner),
                    ("deque_swap",.owner),("deque_swap_remove_front",.owner),("deque_swap_remove_back",.owner),
                    ("deque_front",.owner),("deque_back",.owner),("deque_run_get",.owner),
                    ("deque_range",.owner),("deque_iter_next",.owner),("deque_iter_next_back",.owner),
                    ("deque_resize_copy",.word),("deque_resize_copy",pair)] do
    let req ← IO.ofExcept (deque.query name [ty])
    let some model := chooseRule deque.rules req | throwError "missing model for {name}"
    discard <| IO.ofExcept (model.certify req)

  let src ← Vive.Source.load "../../core/std/tests/collections/intervals.vive"
  let client ← IO.ofExcept (discover src)
  let root ← IO.ofExcept (Client.Root.capture client.checked "main")
  let some (origin,_) := src.texts.find? (fun t => t.1.endsWith "/owned_vector.vive")
    | throwError "missing vector module"
  let vector := client.inModule origin
  for name in ["vector_copy_at","vector_replace","vector_resize_copy","vector_resize_exact"] do
    let req ← IO.ofExcept (vector.query name [.named "Row" []])
    let some model := chooseRule vector.rules req | throwError "missing model for {name}"
    discard <| IO.ofExcept (root.certify req model)

  let src ← Vive.Source.load "../../core/bench/slice-bound-sort/owners.vive"
  let client ← IO.ofExcept (discover src)
  let root ← IO.ofExcept (Client.Root.capture client.checked "natural_residents")
  let some (origin,_) := src.texts.find? (fun t => t.1.endsWith "/slice_natural_order.vive")
    | throwError "missing natural ordering module"
  let natural := client.inModule origin
  let row := Vive.Core.Ty.named "SortResident" []
  let q ← IO.ofExcept (natural.query "slice_sort" [row])
  discard <| IO.ofExcept (root.certify q (Catalog.ResidentSort.stable natural.checked.records row))

  let some (origin,_) := src.texts.find? (fun t => t.1.endsWith "/slice_stable_by.vive")
    | throwError "missing policy ordering module"
  let stable := client.inModule origin
  let order := Vive.Core.Ty.named "ResidentOrder" []
  let key := Vive.Core.Ty.named "MandatoryKey" []
  let tuple := [order,row,key]
  let sort ← IO.ofExcept (stable.query "slice_sort_by_cached_key_with_settlement" tuple)
  let some a := root.lookup? sort | throwError "missing selected cached sort"
  let some g := ViveProofs.Libraries.Resident.Cached.inspect stable.checked.records root.graph a.val.proc true
    | throwError "unrecognized cached sort"
  let project ← IO.ofExcept (stable.query "cache_key" tuple)
  let some proj := root.link? project g.impl.collect.method_ | throwError "unresolved key projection"
  discard <| IO.ofExcept (Client.Installed.execution proj.val)
  let settle ← IO.ofExcept (stable.query "settle_cached_key" [order,key])
  match g.impl.cleanup with
  | .settle _ impl =>
    let some _ := root.link? settle impl.method_ | throwError "unresolved key settlement"

  let nested := Vive.Core.Ty.buf .owner
  let src ← Vive.Source.load "../../core/std/slice_clone.vive"
  discard <| IO.ofExcept (Copying.certify (← IO.ofExcept (discover src)) nested)
  let src ← Vive.Source.load "../../core/std/vector_retain.vive"
  discard <| IO.ofExcept (Editing.Retain.certify (← IO.ofExcept (discover src)) nested)
  let src ← Vive.Source.load "../../core/std/slice_fill.vive"
  discard <| IO.ofExcept (Editing.Fill.certify (← IO.ofExcept (discover src)) nested)
  for (file,name,types) in [("slice","slice_split_at",[nested]),("slice_iter","slice_iter_nth_back",[nested]),
      ("btree","btree_release_empty",[.word,nested]),("btree","btree_init",[.word,nested])] do
    let src ← Vive.Source.load ("../../core/std/"++file++".vive")
    let lib ← IO.ofExcept (discover src)
    let req ← IO.ofExcept (lib.query name types)
    let some model := chooseRule lib.rules req | throwError "missing model for {name}"
    let checked ← IO.ofExcept (model.certify req)
    if name == "btree_init" then
      let cert ← IO.ofExcept (Closed.certify checked.selected)
      let m : Vive.Core.Reference.Memory := {owners:=41,held:=7,attempts:=5,released := #[2]}
      let some out := cert.evaluate? {denyAttempt:=some 7} m #[none,some (.word 0)]
        | throwError "failed to decode B-tree creation"
      let ⟨false,#[none,some (.word 0)],after⟩ := out.val | throwError "expected ordinary B-tree refusal"
      unless after.owners=43 && after.held=7 && after.released = #[2,42,41] && after.attempts=8 do
        throwError "incorrect B-tree allocation rollback"
    if name == "slice_iter_nth_back" then
      let c ← IO.ofExcept (Closed.certify checked.selected)
      let xs := (Array.range 4).map fun id => Vive.Core.Reference.Value.buffer 1 #[.owner id #[17]]
      let args := #[some (Vive.Core.Reference.Value.slice xs 1 4),some (.record [.word 0,.word 3]),some (.word 1),none]
      let some out := c.evaluate? {} {} args | throwError "failed to decode the nested slice"
      let #[_,some (.record [.word 0,.word 1]),_,some (.reference (.buffer 1 #[.owner 2 _]))] := out.val.slots
        | throwError "incorrect reverse lookup or retained interval"

  let src ← Vive.Source.load "../../core/std/slice_chunks.vive"
  let lib ← IO.ofExcept (discover src)
  for exact_ in [false,true] do
    discard <| IO.ofExcept (ChunkFamily.certify lib nested exact_)

  let src ← Vive.Source.load "../../core/std/utf8_borrow.vive"
  discard <| IO.ofExcept (TextViews.borrowed (← IO.ofExcept (discover src)))

  let src ← Vive.Source.load "../../core/std/utf8_view.vive"
  let lib ← IO.ofExcept (discover src)
  let some (origin,_) := src.texts.find? (fun t => t.1.endsWith "/utf8.vive")
    | throwError "missing text construction module"
  discard <| IO.ofExcept (TextViews.owned lib origin)
  discard <| IO.ofExcept (Characters.certify lib)
  discard <| IO.ofExcept (WideText.certify lib)
  let query ← IO.ofExcept (lib.query "utf8_str_get")
  let c ← IO.ofExcept (Closed.certify (← IO.ofExcept (select query)))
  let bytes := Vive.Core.Reference.Value.buffer 8 #[.octet 32,.octet 0xc3,.octet 0xa9,.octet 10]
  let text := Vive.Core.Reference.Value.reference (.record [.record [bytes,.word 4]])
  let view := Vive.Core.Reference.Value.record [.word 1,.word 3]
  let fields := #[some text,some view,some (.word 0),some (.word 1),none]
  let some bad := c.evaluate? {} {} fields | throwError "missing UTF-8 range result"
  unless !bad.val.ok do throwError "accepted a cut inside a two-byte scalar"
  let some good := c.evaluate? {} {} (fields.set! 3 (some (.word 2))) | throwError "missing shifted UTF-8 range result"
  let #[_,_,_,_,some (.record [.word 1,.word 3])] := good.val.slots | throwError "incorrect absolute endpoints"

  let src ← Vive.Source.load "../../core/std/cursor.vive"
  discard <| IO.ofExcept (Cursors.certify (← IO.ofExcept (discover src)))

  let src ← Vive.Source.load "../../core/std/boxed_slice.vive"
  let lib ← IO.ofExcept (discover src)
  discard <| IO.ofExcept (Boxed.certify lib nested)

  let src ← Vive.Source.load "../../core/std/linked_list.vive"
  let lib ← IO.ofExcept (discover src)
  let requests := Requests.withTypes lib fun e => [if e.val.proc.sourceName == "list_contains" then .owner else nested]
  let module_ ← IO.ofExcept (certifyModule lib requests)
  IO.println s!"linked_list: {module_.rows.length} public owning instances"
  let req ← IO.ofExcept (lib.query "list_pop_back" [nested])
  let s ← IO.ofExcept (select req)
  let cert ← IO.ofExcept (Closed.certify s)
  let item := Vive.Core.Reference.Value.buffer 1 #[.owner 33 #[17]]
  let list := Vive.Core.Reference.Value.record
    [.indexed 1 #[none,some item],.owner 7 #[0,0,0,0],.word 2,.word 2,.word 2,.word 1]
  let some out := cert.evaluate? {} {} #[some list,none] | throwError "failed to decode the occupied list"
  let #[some (.record [.indexed 0 #[none,none],.owner 7 #[0,0,0,1],.word 0,.word 0,.word 2,.word 2]),
        some (.buffer 1 #[.owner 33 #[17]])] := out.val.slots
    | throwError "incorrect free chain or transferred nested owner"

  let src ← Vive.Source.load "../../core/std/list_into_iter.vive"
  let lib ← IO.ofExcept (discover src)
  discard <| IO.ofExcept (certifyModule lib (Requests.withTypes lib (fun _ => [nested])))

  for job in jobs do IO.ofExcept job.get
