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

run_cmd
  let file := "../../surface/spec/examples/checked-division.vive"
  let text ← IO.FS.readFile file
  let files ← Vive.Source.load file
  let program ← IO.ofExcept (Vive.Compiler.Correspondence.Lexical.Program.fromFiles files)
  for name in ["quotient", "remainder"] do
    let p ← IO.ofExcept (Exports.certifyText text name {symbol := "vive_" ++ name})
    let expr ← IO.ofExcept p.value.expression
    let doc ← IO.ofExcept (Exports.Document.certifyFiles files name {symbol := "vive_" ++ name})
    for (x,y) in ([(19,4),(19,0),(0xffffffffffffffff,1)] : List (UInt64 × UInt64)) do
      let goal := if y == 0 then none else some (if name == "quotient" then x / y else x % y)
      let slots := Vive.Compiler.Correspondence.Lexical.callArgs [x,y]
      let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 999) true)
      let some (_,source) := program.execute 50 (some name) [x,y] | throwError "expected source result"
      let .returned ok output := doc.code.run (Exports.scalarInputs [x,y]) 0 caller 50
        | throwError "expected {name} to return"
      unless expr.answer slots == goal && source == goal && ok == source.isSome && Exports.hostResult 0 ok output == source do
        throwError "incorrect {name} result for {x}, {y}"

run_cmd
  for (body,expected) in [("return 18446744073709551615;", Exports.Executable.Outcome.exited 0 "18446744073709551615\n"),
                          ("n:W:=18446744073709551615; return n+1;", .exited 1 "")] do
    let text := "module top; pub domain W=0..18446744073709551615; pub main() -> W { " ++ body ++ " }"
    let doc ← IO.ofExcept (Expressions.Document.certifyText text "main")
    let e ← IO.ofExcept (Exports.Executable.read doc.input doc.graph)
    unless e.execute 50 == expected do throwError "incorrect main observation for {body}"

run_cmd
  let source ← IO.FS.readFile "../../surface/spec/examples/checked-division.vive"
  let text := source ++ "\npub divide(x:Count,y:Count)->Count { return quotient(x,y); }"
  let c ← IO.ofExcept (Exports.Document.certifyText text "divide" {symbol := "vive_divide"})
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
  for (den,status,answer) in [(4,true,5),(0,false,99)] do
    let .returned flag out := c.code.run [23,den] 0 caller 30 | throwError "missing nested division return"
    unless flag == status && (out 0).bind (·.contents) == some answer do throwError "incorrect nested division"

  let input ← Vive.Compiler.load "../../core/spec/examples/literal-divmod.vive"
  let (graph,_) ← IO.ofExcept (input.prepareRoots "main")
  let e ← IO.ofExcept (Exports.Executable.read input graph)
  unless e.execute 30 == .exited 0 "31\n" do throwError "incorrect main result after the table call"
