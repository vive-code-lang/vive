-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax

namespace Vive.Surface

/-- Choose fallthrough after the blocks have been laid out. Invert an unsigned comparison
    when its false edge is next, so equivalent early returns expose the same check to Core. -/
def fallthrough (lines : Array Source.Line) : Array Source.Line := Id.run do
  let mut next : List String := []
  let mut out := lines
  for offset in [:out.size] do
    let i := out.size-1-offset
    let line := out[i]!
    match line.words with
    | [label] =>
      next := if label.endsWith ":" then label.dropRight 1 :: next else []
    | [cmp,a,b,"->",yes,no] =>
      if next.contains yes then
        out := out.set! i {line with content := [cmp,a,b,"else",no]}
      else if next.contains no then
        if cmp == "lt" then out := out.set! i {line with content := ["le",b,a,"else",yes]}
        else if cmp == "le" then out := out.set! i {line with content := ["lt",b,a,"else",yes]}
      next := []
    | _ => next := []
  return out

end Vive.Surface
