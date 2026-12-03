-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Coverage.File
import ViveProofs.Ownership

/-! Read the declared provider and its actual Surface clients. The
two clients differ in the precedence of refused finalizers. Their
selected instructions must distinguish that case. -/
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

run_cmd
  let base := "../../surface/tests/resources/stack-four/"
  let provider : System.FilePath := base ++ "library.vive"
  let client ← Coverage.loadFile "../../surface/spec/examples/scoped-duty-matches.vive" (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let keep ← IO.ofExcept <| ViveProofs.Ownership.certify client.program catalog "run_keep"
  let replace ← IO.ofExcept <| ViveProofs.Ownership.certify client.program catalog "run_replace"
  if (Marked.certify replace.source keep.proc).isOk then
    throwError "the keep worker accepted a replacing source policy"
  let stack ← Coverage.loadFile (base ++ "program.vive") (some provider)
  let .client catalog := stack.evidence | throwError "missing provider catalog"
  for root in ["run3", "run4"] do
    let c ← IO.ofExcept <| ViveProofs.Ownership.certify stack.program catalog root
    let a :: b :: rest := c.prefix_.plan.scopes | throwError "missing acquisition pair"
    -- The provider returns an intermediate scalar beside its owner.
    -- Check sensitivity to an erroneous selection of that slot.
    let wrong := {c.prefix_.plan with scopes := {a with output := 1} :: b :: rest}
    if (Marked.validate c.proc wrong.protocol).isOk then
      throwError "{root} accepted the wrong slot as the first acquired owner"

