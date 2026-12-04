-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.ABI.Resources.Public

open Vive Core
open ViveProofs.ABI.Resources

run_cmd
  for (path,root,ty,old,changed) in [
      ("tests/integration/place_values/values.vive","staged",Ty.named "Pair" [],"p->f1","p->f0"),
      ("tests/integration/objects/packets.vive","owners",Ty.array 2 .owner,"i = 2; i--","i = 1; i--")] do
    let files ← Source.load ("../../core/" ++ path)
    let f ← IO.ofExcept (verifyFiles files root ty)
    let parts := f.product.unit.declarations
    let wrong := C.Resources.read (parts.map (·.replace old changed))
    if (Compiler.Rendered.Resources.inspect wrong f.entry.lowering ty).isOk then
      throwError "accepted a destructor that skips an owning member"
