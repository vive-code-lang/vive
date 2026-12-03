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
    let some model := chooseRule registry req | throwError "missing model for {name}"
    discard <| IO.ofExcept (model.certify req)

  let nested := Vive.Core.Ty.buf .owner
  for (file,name,types) in [("slice","slice_split_at",[nested]),("slice_iter","slice_iter_nth_back",[nested]),
      ("btree","btree_release_empty",[.word,nested])] do
    let src ← Vive.Source.load ("../../core/std/"++file++".vive")
    let lib ← IO.ofExcept (discover src)
    let req ← IO.ofExcept (lib.query name types)
    let some model := chooseRule registry req | throwError "missing model for {name}"
    discard <| IO.ofExcept (model.certify req)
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
