-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.Authored

open ViveProofs.Libraries.Authored

run_cmd
  let src ← Vive.Source.load "../../core/std/sparse_clear.vive"
  let lib ← IO.ofExcept (discover src)
  let req ← IO.ofExcept (lib.query "sparse_clear" [.owner])
  let cert ← IO.ofExcept (Catalog.sparse.certify req)
  IO.println s!"sparse_clear<owner>: {cert.proof.cost.rate} instructions per live value"

  let src ← Vive.Source.load "../../core/std/utf8.vive"
  let lib ← IO.ofExcept (discover src)
  let req ← IO.ofExcept (lib.query "utf8_validate")
  let cert ← IO.ofExcept (Catalog.utf8.certify req)
  IO.println s!"utf8_validate: {cert.proof.cost.rate} instructions per byte"

  let src ← Vive.Source.load "../../core/std/owned_vector.vive"
  let lib ← IO.ofExcept (discover src)
  for name in ["vector_init","vector_get"] do
    let req ← IO.ofExcept (lib.query name [.word])
    let some model := chooseRule lib.rules req | throwError "missing model for {name}"
    discard <| IO.ofExcept (model.certify req)

  for family in ["slice_match","slice_search","structural_keys","slice_natural_order","stable_sort"] do
    let src ← Vive.Source.load ("../../core/std/"++family++".vive")
    let lib ← IO.ofExcept (discover src)
    let requests := Requests.withTypes lib fun e => e.val.proc.params.map (fun _ => .owner)
    discard <| IO.ofExcept (certifyModule lib requests)

  let nested := Vive.Core.Ty.buf .owner
  for (file,name,types) in [("slice","slice_split_at",[nested]),("slice_iter","slice_iter_nth_back",[nested]),
      ("btree","btree_release_empty",[.word,nested]),("btree","btree_init",[.word,nested])] do
    let src ← Vive.Source.load ("../../core/std/"++file++".vive")
    let lib ← IO.ofExcept (discover src)
    let req ← IO.ofExcept (lib.query name types)
    let some model := chooseRule lib.rules req | throwError "missing model for {name}"
    discard <| IO.ofExcept (model.certify req)
    if name == "btree_init" then
      let s ← IO.ofExcept (select req)
      let cert ← IO.ofExcept (Closed.certify s)
      let m : Vive.Core.Reference.Memory := {owners:=41,held:=7,attempts:=5,released := #[2]}
      let some out := cert.evaluate? {denyAttempt:=some 7} m #[none,some (.word 0)]
        | throwError "failed to decode B-tree creation"
      let ⟨false,#[none,some (.word 0)],after⟩ := out.val | throwError "expected ordinary B-tree refusal"
      unless after.owners=43 && after.held=7 && after.released = #[2,42,41] && after.attempts=8 do
        throwError "incorrect B-tree allocation rollback"
    if name == "slice_iter_nth_back" then
      let s ← IO.ofExcept (select req)
      let c ← IO.ofExcept (Closed.certify s)
      let xs := (Array.range 4).map fun id => Vive.Core.Reference.Value.buffer 1 #[.owner id #[17]]
      let args := #[some (Vive.Core.Reference.Value.slice xs 1 4),some (.record [.word 0,.word 3]),some (.word 1),none]
      let some out := c.evaluate? {} {} args | throwError "failed to decode the nested slice"
      let #[_,some (.record [.word 0,.word 1]),_,some (.reference (.buffer 1 #[.owner 2 _]))] := out.val.slots
        | throwError "incorrect reverse lookup or retained interval"

  let src ← Vive.Source.load "../../core/std/slice_chunks.vive"
  let lib ← IO.ofExcept (discover src)
  for exact_ in [false,true] do
    discard <| IO.ofExcept (ChunkFamily.certify lib nested exact_)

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
