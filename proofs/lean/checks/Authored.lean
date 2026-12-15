-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Libraries.Authored
import ViveProofs.Libraries.Resident.Cached.Capture

open ViveProofs.Libraries.Authored

private def libraries : List String :=
  ["byte_io", "byte_copy", "byte_plane", "vector_transfer", "vector_resize", "sequence_resize", "fixed_rows",
   "vector_storage", "vector_indexed", "vector_bulk", "vector_into_iter", "vector_pop_if",
   "deque_storage", "owned_deque", "deque_shrink", "deque_into_iter", "deque_iter_mut", "deque_mut_slices",
   "slice_split_predicate", "slice_search_by", "binary16", "bfloat16", "bfloat16_bits",
   "ieee_order", "int_float", "float_int", "slice_join", "vector_extend_within", "vector_from_slice", "slice_clone",
   "compaction", "vector_retain", "dedup", "slice_fill", "utf16_unit", "utf8_scalar", "byte_buffer",
   "slice_chunk_by", "slice_split_inclusive", "slice_match", "slice_compare", "slice_search",
   "structural_keys", "slice_natural_order", "stable_sort"]

private def checkLibrary (family : String) : IO Unit := do
  let src ← Vive.Source.load ("../../core/std/"++family++".vive")
  let lib ← IO.ofExcept (discover src)
  let requests := Requests.withTypes lib fun e =>
    let name := e.val.proc.sourceName
    if name.startsWith "resize_clone_" then [Vive.Core.Ty.buf .owner,.owner] else
      let ty : Vive.Core.Ty :=
        if ["deque_resize_copy","vector_extend_copy_within","vector_from_slice","slice_join_copy"].contains name then .word
        else if family == "vector_bulk" || ["vector_replace","vector_copy_at"].contains name then .array 2 .octet
        else .owner
      e.val.proc.params.map (fun _ => ty)
  discard <| IO.ofExcept (certifyModule lib requests)

private def withClient (file proc family : String)
    (check : {files : Files} → (lib : Inventory files) → Client.Root lib.checked proc → IO Unit) : IO Unit := do
  let src ← Vive.Source.load ("../../core/bench/"++file++".vive")
  let client ← IO.ofExcept (discover src)
  let root ← IO.ofExcept (Client.Root.capture client.checked proc)
  let some (origin,_) := src.texts.find? (fun t => t.1.endsWith ("/"++family++".vive"))
    | throw (IO.userError s!"missing {family} module")
  check (client.inModule origin) root

private def checkClient (file proc family : String) (ty : Vive.Core.Ty) (names : List String) : IO Unit :=
  withClient file proc family fun lib root => do
    for name in names do
      let req ← IO.ofExcept (lib.query name [ty])
      let some model := chooseRule lib.rules req | throw (IO.userError s!"missing model for {name}")
      discard <| IO.ofExcept (root.certify req model)

open Vive.Core.Reference.Library.VectorDedup in
private def checkDeduplication : IO Unit := do
  withClient "vector-dedup/samples" "dedup_samples" "dedup" fun lib root => do
    discard <| IO.ofExcept (Deduplication.structural (lib:=lib) root (.named "Sample" []))
  withClient "vector-dedup-by/shared-owners" "shared_history" "vector_dedup_by" fun lib root => do
    discard <| IO.ofExcept (Deduplication.borrowed (lib:=lib) root (.named "Trace" []) (.named "SharedTicket" []))
  withClient "vector-dedup-by/shared-cost" "dedup_cost" "vector_dedup_by" fun lib root => do
    discard <| IO.ofExcept (Deduplication.borrowed (lib:=lib) root (.named "CostProjection" []) .word)
  withClient "vector-dedup-by/projected-owners" "projected_owners" "vector_dedup_by" fun lib root => do
    let policy := Vive.Core.Ty.named "KeyProjection" []
    let settle := Vive.Core.Ty.named "KeyCleanup" []
    let row := Vive.Core.Ty.named "KeyedResident" []
    discard <| IO.ofExcept (Deduplication.mutable (lib:=lib) root policy settle row)
    discard <| IO.ofExcept (Deduplication.projected (lib:=lib) root policy settle row (.named "TemporaryKey" []))
  withClient "vector-dedup-by/trace" "dedup_trace" "vector_dedup_by" fun lib root => do
    let policy := Vive.Core.Ty.named "Visits" []
    let implicit_ (name : String) (types : List Vive.Core.Ty) := do
      let q ← IO.ofExcept (lib.query name types)
      let some entry := root.lookup? q | throw (IO.userError s!"missing {name}")
      let some worker := Adjacent.implicit? root.graph entry.val.proc
        | throw (IO.userError s!"{name} no longer wraps the default settlement")
      return worker.public_.cert.worker.cert.h
    let some g := Adjacent.mutable? (←implicit_ "vector_dedup_by_with" [policy,.owner])
      | throw (IO.userError "changed mutable decision")
    discard <| IO.ofExcept (Deduplication.target (lib:=lib) root "same_vector_dedup_items" [policy,.owner] g.predicate)
    let some k := Adjacent.projected? (←implicit_ "vector_dedup_by_key" [policy,.owner,.word])
      | throw (IO.userError "changed projected decision")
    discard <| IO.ofExcept (Deduplication.target (lib:=lib) root "project_vector_dedup_key" [policy,.owner,.word] k.project)
    unless (Deduplication.defaultKey? lib.checked.records k .word).isSome do
      throw (IO.userError "changed implicit key equality or settlement")

run_cmd
  let jobs ← libraries.mapM fun family => IO.asTask (checkLibrary family)
  for (path,ctor) in [("resident","#`zero_8_Resident"),("byte_pool","#`zero_9_ByteTable")] do
    let lib ← IO.ofExcept (discover (← Vive.Source.load ("../../core/std/"++path++".vive")))
    let q ← IO.ofExcept (lib.query ctor [.owner])
    let some model := chooseRule lib.rules q | throwError "missing empty constructor for {path}"
    discard <| IO.ofExcept (model.certify q)
  withClient "map-entry/pending" "entry_trace" "owned_map_core" fun lib root => do
    let q ← IO.ofExcept (lib.query "map_entry" [.named "EntryKey" [],.named "EntryPending" []])
    let some model := chooseRule lib.rules q | throw (IO.userError "missing structural entry model")
    discard <| IO.ofExcept (root.certify q model)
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

  for (family,names) in [("vector_storage",["vector_init","vector_get"]),("vector_bulk",["vector_fill_reserved"])] do
    let lib ← IO.ofExcept (discover (← Vive.Source.load ("../../core/std/"++family++".vive")))
    for name in names do
      let req ← IO.ofExcept (lib.query name [.word])
      let some model := chooseRule lib.rules req | throwError "missing model for {name}"
      discard <| IO.ofExcept (model.certify req)

  let pair := Vive.Core.Ty.array 2 .octet
  let storage ← IO.ofExcept (discover (← Vive.Source.load "../../core/std/deque_storage.vive"))
  discard <| IO.ofExcept (DequeTransfer.certify storage .owner)
  let projected : List (String × String × String × Vive.Core.Ty × Vive.Core.Ty × Vive.Core.Ty) :=
    [("bench/deque-search/by.vive","simple_queries","deque_binary_search_by_key",
      .named "CountedQuery" [],.named "SearchItem" [],.word),
     ("std/tests/collections/deque_projection.vive","main","deque_binary_search_by_key_with_settlement",
      .named "Policy" [],.word,.named "Key" [])]
  for (file,entry,name,policy,item,key) in projected do
    let source ← Vive.Source.load ("../../core/"++file)
    let client ← IO.ofExcept (discover source)
    let some (origin,_) := source.texts.find? (fun t => t.1.endsWith "/deque_search.vive")
      | throwError "missing deque search source"
    let root ← IO.ofExcept (Client.Root.capture client.checked entry)
    let req ← IO.ofExcept ((client.inModule origin).query name [policy,item,key])
    let some installed := root.lookup? req | throwError "missing {name}"
    let some _ := DequeProtocol.Projected.inspect client.checked.records root.graph installed.val.proc key
      | throwError "unrecognized projected search {name}"
  let deque ← IO.ofExcept (discover (← Vive.Source.load "../../core/std/owned_deque.vive"))
  let req ← IO.ofExcept (deque.query "deque_resize_copy" [pair])
  let some model := chooseRule deque.rules req | throwError "missing deque_resize_copy model"
  discard <| IO.ofExcept (model.certify req)

  let src ← Vive.Source.load "../../core/std/tests/collections/intervals.vive"
  let client ← IO.ofExcept (discover src)
  let root ← IO.ofExcept (Client.Root.capture client.checked "main")
  for (family,names) in [("vector_indexed",["vector_copy_at","vector_replace"]),
                         ("vector_bulk",["vector_resize_copy","vector_resize_exact"])] do
    let some (origin,_) := src.texts.find? (fun t => t.1.endsWith ("/"++family++".vive"))
      | throwError "missing {family} module"
    let vector := client.inModule origin
    for name in names do
      let req ← IO.ofExcept (vector.query name [.named "Row" []])
      let some model := chooseRule vector.rules req | throwError "missing model for {name}"
      discard <| IO.ofExcept (root.certify req model)

  checkClient "vector-dedup-by/held" "held_trace" "vector_dedup_by" (.named "Duty" [])
    ["vector_dedup_by","vector_dedup_pair","vector_dedup_same","vector_dedup_distinct","vector_dedup_finish"]
  checkDeduplication
  let splice ← IO.ofExcept (discover (← Vive.Source.load "../../core/std/vector_splice.vive"))
  discard <| IO.ofExcept (SplicingVector.certify splice .owner)
  discard <| IO.ofExcept (SplicingVector.disposable splice .owner)
  checkClient "vector-splice/owners" "splice_case" "vector_splice" (.named "Cell" [])
    ["vector_splice","vector_splice_len","vector_splice_next","vector_splice_next_back","vector_splice_finish_empty"]
  checkClient "vector-splice/auto_close" "auto_close" "vector_splice" .owner ["vector_splice","vector_splice_close"]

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
      discard <| IO.ofExcept ((Catalog.Allocation.tree false).certify req)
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
