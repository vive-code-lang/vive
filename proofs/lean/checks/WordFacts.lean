-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
import ViveProofs.Optimization.WordFacts.Physical.Invocation

open Vive.Core
open ViveProofs.Optimization.WordFacts.Physical

run_cmd
  let p ← Vive.Compiler.load "../../core/bench/optimizer/constants/control.vive"
  let args := fun n => if n == "adjust" then #[some (9 : UInt64)] else #[]
  discard <| IO.ofExcept (check p "main" args)
  if (check p "main" (fun n => if n == "adjust" then #[some 10] else #[])).isOk then
    throwError "accepted a different argument at the call of adjust"

  -- A branch chooses between shifts by 64 and 65, which have different
  -- effects after the shift count is reduced modulo the machine width.
  let main ← IO.ofExcept (p.procedure "main")
  let c := SSA.WordFacts.contextOf main #[]
  let altered := c.params.map fun _ param => param.rename fun v =>
    if v == .literal 65 then .literal 64 else v
  if (inspect (retention p .unrestricted) {c with params := altered}).isOk then
    throwError "accepted an altered incoming shift count at the join"
