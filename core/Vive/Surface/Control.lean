-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax

namespace Vive.Surface

/-- Choose fallthrough after the blocks have been laid out. Invert an unsigned comparison
    when its false edge is next, so equivalent early returns expose the same check to Core. -/
def fallthrough (lines : Array Source.Line) : Array Source.Line := Id.run do
  let mut next : List String := []
  let mut out := lines
  for offset in [:lines.size] do
    let i := lines.size-1-offset
    let line := lines[i]!
    match Source.statement line.words with
    | (some label,[]) => next := label :: next
    | _ =>
      if let [cmp,a,b,"->",yes,no] := line.words then
        let words := if next.contains yes then [cmp,a,b,"else",no]
          else if next.contains no && cmp == "lt" then ["le",b,a,"else",yes]
          else if next.contains no && cmp == "le" then ["lt",b,a,"else",yes]
          else line.words
        out := out.set! i {line with words}
      next := []
  return out

end Vive.Surface
