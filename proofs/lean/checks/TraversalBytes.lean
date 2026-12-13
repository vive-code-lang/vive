-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Traversal.Bytes

open ViveProofs Traversal.Bytes Vive.Core.Reference.Library.Bytes

run_cmd
  let path ← IO.FS.realPath "../../core/tests/integration/source_forms/byte_effects.vive"
  let client ← Vive.Source.load path
  let operations : List (String × Access.Operation) :=
    [("byte_length",.length),("load_byte",.load),("store_byte",.store),("write_then_refuse",.writeThenRefuse)]
  for (name,op) in operations do
    discard <| IO.ofExcept (access (← IO.ofExcept (Surface.certify client name)) name op)

  discard <| IO.ofExcept (visitor (← IO.ofExcept (Surface.certify client "bridge")) "bridge" .bridge)
  let program ← IO.ofExcept (Surface.certify client "run")
  discard <| IO.ofExcept (visitor program "visit" .serial)
  discard <| IO.ofExcept (walk program "walk")
  discard <| IO.ofExcept (run program)
  for byValue in [false,true] do
    let req : Vive.Compiler.Rendered.Request := {
      symbol := "vive_walk", options := {valueRoots := if byValue then ["vive_walk"] else []}}
    discard <| IO.ofExcept (Traversal.Bytes.Rendered.certify req client "run")

  -- On a representable byte the two visitors report the same Err(19).
  -- Only the original performs the store before that return.
  let source ← IO.FS.readFile path
  let store := "  cell[0] = next\n"
  let stop := "  if refuse != 0 && logical == stop return 1, 19\n"
  let text := source.replace (store ++ stop) (stop ++ store)
  let altered ← Vive.Source.load path [(path.toString,text)]
  let t ← IO.ofExcept (Surface.certify altered "run")
  if (visitor t "visit" .serial).isOk then throwError "accepted refusal before write"

  -- Moving the scalar check changes which bytes survive refusal.
  let visit := "    status result := visit(edit input[logical,1], logical, stop, refuse)?\n    if status != 0 return 1, result\n"
  let check := "    if flow == 2\n      guard level <= 2\n"
  let text := source.replace (visit ++ check) (check ++ visit)
  let altered ← Vive.Source.load path [(path.toString,text)]
  let t ← IO.ofExcept (Surface.certify altered "run")
  if (walk t "walk").isOk then throwError "accepted a scalar refusal before the visitor"

  -- This change preserves the public result for nonempty views.
  let text := source.replace "store_byte(edit input, 0, 201)" "store_byte(edit input, 0, 200)"
  let altered ← Vive.Source.load path [(path.toString,text)]
  let t ← IO.ofExcept (Surface.certify altered "run")
  if (run t).isOk then throwError "accepted the wrong parent edit after refusal"
