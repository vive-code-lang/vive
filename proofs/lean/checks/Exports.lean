-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Exports

/-! Replay a public result from a retained source, including refusal
    at input validation and refusal inside the worker. -/
open ViveProofs
run_cmd
  let files ← Vive.Source.load "../../core/tests/integration/integers/kernels.vive"
  let t ← IO.ofExcept (Surface.certify files "update")
  let c ← IO.ofExcept (Exports.certify t.selected {symbol := "vive_update"})
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .int (some 999) true)
  for (x, y, status, result) in [(-41,0,false,999), (-40,100,true,60), (99,2,false,999)] do
    let .returned ok store := c.run [x,y] 3 caller 100 | throwError "expected return"
    unless ok == status && (store 3).bind (·.contents) == some result && store 2 == caller 2 do
      throwError "incorrect public result for {x}, {y}"
  for (before, after_) in [("&x0, &x1","&x1, &x0"), ("*result = x2","*result = x1"),
                           ("UINT64_C(100)","UINT64_C(99)")] do
    let changed := c.call.text.replace before after_
    unless changed != c.call.text do throwError "edit missed wrapper"
    let product := {c.product with unit := {c.product.unit with
      definitions := c.product.unit.definitions.dropLast ++ [changed]}}
    if (Vive.Core.Native.ScalarC.inspectExport t.selected.graph "update" product).isOk then
      throwError "accepted {after_}"
