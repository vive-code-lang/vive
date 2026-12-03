-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Angles
import ViveProofs.Grammar.Search

/-! Each production token contributes a direct edge to the next token.
For `>>` the graph also offers two angle closers through a fresh position.
The chart chooses these edges by grammatical context, so one procedure can
have nested type parameters and a right shift. -/

namespace ViveProofs.Grammar
open Vive.Surface (Token)

private def choices (tokens : List Token) : Array (List (Nat × Angles.Mark)) := Id.run do
  let mut edges := #[]
  for token in tokens do
    let next := edges.size + 1
    if token.text == ">>" then
      edges := edges.push [(next + 1, .raw token), (next, .first token)]
      edges := edges.push [(next + 1, .second token)]
    else
      edges := edges.push [(next, .raw token)]
  return edges

/-- Propose a path through the original tokens and a tree for that path.
    The marked vocabulary admits split edges only at type closers. -/
def searchMixed (g : Rules) (v : Vocabulary Token) (r : Rule) (raw : List Token) :
    Option (Tree × List Angles.Mark) :=
  searchPath (Angles.rules g) (Angles.vocabulary v) r (choices raw)

end ViveProofs.Grammar
