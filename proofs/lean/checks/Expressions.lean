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
  let edited ← IO.ofExcept (Vive.Source.Files.embedded [("round.vive",text.replace "+%" "+")])
  let d ← IO.ofExcept (WordProcedure.certifyFile edited "rounded")
  if (Expression.certify c.source d.proc).isOk then
    throwError "accepted checked addition in place of wrapping addition"
