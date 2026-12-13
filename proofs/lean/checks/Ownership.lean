-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Embedded
import Vive.Compiler.Correspondence.Frame
import ViveProofs.Surface.Frontend

open Vive.Core Vive.Compiler.Correspondence

-- Both declarations return a loan of the same type. Changing only its
-- origin must invalidate the contract for the original worker.
run_cmd
  let text := "pub record Pair a:word b:word
pub fn loan(x:ref<Pair>, y:ref<Pair>) -> r:ref<word>@x
  return &x.a
"
  let files ← IO.ofExcept (Vive.Source.Files.embedded [("loan.vive",text)])
  let t ← IO.ofExcept (ViveProofs.Surface.certify files "loan")
  let source ← IO.ofExcept (fileSources files t.input "loan")
  let q ← IO.ofExcept (t.selected.graph.procedure "loan")
  discard <| IO.ofExcept (Frame.contract source q)
  let changed := (text.replace "@x" "@y").replace "&x.a" "&y.a"
  let altered ← IO.ofExcept (Vive.Source.Files.embedded [("loan.vive",changed)])
  let u ← IO.ofExcept (ViveProofs.Surface.certify altered "loan")
  if (Frame.contract source (← IO.ofExcept (u.selected.graph.procedure "loan"))).isOk then
    throwError "accepted a different loan parent"
