-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Traversal.Bytes

open ViveProofs Traversal.Bytes Vive.Core.Reference.Library.Bytes

run_cmd
  let dir := "../../surface/tests/libraries/"
  let lib := dir ++ "mutable-bytes/provider.vive"
  let candidate ← Supplied.Snapshot.load (dir ++ "mutable-bytes/candidate.vive") lib
  let select ← IO.ofExcept (Supplied.prepare candidate)
  let operations : List (String × String × Access.Operation) :=
    [("length","byte_length",.length),("load","load_byte",.load),
     ("store","store_byte",.store),("refuse","write_then_refuse",.writeThenRefuse)]
  for (root,name,op) in operations do
    discard <| IO.ofExcept (access (← IO.ofExcept (select root)) name op)

  let bridge ← Supplied.Snapshot.load (dir ++ "scoped-traversal-bridge/visitor.vive") lib
  discard <| IO.ofExcept (visitor (← IO.ofExcept (Supplied.certify bridge "visit")) "visit" .bridge)
  let path ← IO.FS.realPath (dir ++ "scoped-byte-traversal/source.vive")
  let client ← Supplied.Snapshot.load path lib
  let program ← IO.ofExcept (Supplied.certify client "run")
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
  let store := "written := store_byte(cell,0,Value(prior)+Value(logical)+1)?;"
  let stop := "if refuse && logical == stop { return Err(19); }"
  let text := source.replace (store ++ "\n    " ++ stop) (stop ++ "\n    " ++ store)
  let altered ← Supplied.Snapshot.load path lib (.ofList [(path.toString,text)])
  let t ← IO.ofExcept (Supplied.certify altered "run")
  if (visitor t "visit" .serial).isOk then throwError "accepted refusal before write"

  -- Moving the scalar check changes which bytes survive a trap.
  let visit := "visited := visit(input[logical..logical+1],logical,stop,refuse)?;"
  let check := "if flow == 2 { checked := Small(guard); }"
  let text := source.replace (visit ++ "\n        " ++ check) (check ++ "\n        " ++ visit)
  let altered ← Supplied.Snapshot.load path lib (.ofList [(path.toString,text)])
  let t ← IO.ofExcept (Supplied.certify altered "run")
  if (walk t "walk").isOk then throwError "accepted a cast trap before the visitor"

  -- This change preserves the public result for nonempty views.
  let text := source.replace "store_byte(input,0,201)" "store_byte(input,0,200)"
  let altered ← Supplied.Snapshot.load path lib (.ofList [(path.toString,text)])
  let t ← IO.ofExcept (Supplied.certify altered "run")
  if (run t).isOk then throwError "accepted the wrong parent edit after refusal"
