-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Embedded
import ViveProofs.Expressions.Reader

open Vive.Core Vive.Compiler.Correspondence ViveProofs.Expressions

run_cmd
  let text := "pub fn rounded(x y:word):word
  q := x / y
  return q +% 1
"
  let files ← IO.ofExcept (Vive.Source.Files.embedded [("round.vive",text)])
  let c ← IO.ofExcept (WordProcedure.certifyFile files "rounded")
  let answer := fun x y => c.checked.answer #[some (.word x),some (.word y),none]
  unless answer 21 4 == some 6 && answer (-1) 1 == some 0 && answer 5 0 == none do
    throwError "wrong answer for division followed by a wrapping addition"
  for sum in ["q + 1","1 + q"] do
    let edited ← IO.ofExcept (Vive.Source.Files.embedded [("round.vive",text.replace "q +% 1" sum)])
    let d ← IO.ofExcept (WordProcedure.certifyFile edited "rounded")
    let next := fun x => d.checked.answer #[some (.word x),some (.word 1),none]
    unless next (-2) == some (-1 : UInt64) && next (-1) == none do
      throwError "wrong overflow boundary for {sum}"
    if (Expression.certify c.source d.proc).isOk then
      throwError "accepted checked addition in place of wrapping addition"

run_cmd
  let expression := fun body : String => do
    let text := "pub fn value(x y:word):word => " ++ body
    let files ← IO.ofExcept (Vive.Source.Files.embedded [("word.vive",text)])
    let c ← IO.ofExcept (WordProcedure.certifyFile files "value")
    pure fun x y => c.checked.answer #[some (.word x),some (.word y),none]
  let product ← expression "x * y"
  let half := (1 : UInt64) <<< 32
  unless product (-1) 1 == some (-1) && product half half == none do
    throwError "wrong checked product at the word boundary"
  let scale ← expression "3 * x + y * 0"
  let third := (-1 : UInt64) / 3
  unless scale third (-1) == some (-1) && scale (third+1) 0 == none do
    throwError "wrong checked product with a literal factor"
  let shift ← expression "(x << y) << 3"
  let high := (1 : UInt64) <<< 63
  unless shift 1 60 == some high && shift 1 61 == none && shift 0 64 == none do
    throwError "wrong checked shift at the word boundary"

run_cmd
  let files := fun target => Vive.Source.Files.embedded [
    ("client.vive","import \"ops.vive\" as lane\npub fn step(n:word):word => " ++ target),
    ("ops.vive","pub fn avg(a b bits:word):word\n  guard a != 0\n  return a")]
  let packed ← IO.ofExcept (WordProcedure.certifyFile (← IO.ofExcept (files "lane.avg(n,3,8)")) "step")
  let quoted ← IO.ofExcept (ViveProofs.Surface.certify (← IO.ofExcept (files "lane.`avg`(n,3,8)?")) "step")
  let source ← IO.ofExcept (WordProcedure.authored quoted)
  unless packed.checked.answer #[some (.word 17),none] == some 10 do
    throwError "wrong packed average"
  let some worker := quoted.selected.graph.findProc? "step" | throwError "missing quoted caller"
  discard <| IO.ofExcept (Expression.certify source worker)
  if (Expression.certify source packed.proc).isOk || (Expression.certify packed.source worker).isOk then
    throwError "interchanged a packed operation and a quoted module call"
