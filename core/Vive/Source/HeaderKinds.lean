-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Physical-row dispatch observes the same whitespace boundaries as
    the source reader. Each keyword begins at the current position.
    The next word starts after its whole intervening gap. -/
namespace Vive.Source

namespace RowHead

def after? (s : Substring) (key : String) : Option Substring := do
  let tail ← s.dropPrefix? key.toSubstring
  if !tail.isEmpty && tail.front.isWhitespace then some tail.trimLeft else none

def begins (s : Substring) : List String → Bool
  | [] => true
  | k::ks => (after? s k).any (begins · ks)

end RowHead

def Bodies.assemblyWords := ["private","asm","fn"]

def Bodies.logicalHead (s : Substring) :=
  [["fn"],["private","fn"],["policy","fn"],["extern"],["pub","extern"],Bodies.assemblyWords].any (RowHead.begins s)

end Vive.Source

namespace Vive.Surface.Frame.Interface

def keywords := ["interface", "impl", "dynamic"]

def starts (s : Substring) :=
  let row := (Source.RowHead.after? s "private").getD s
  (row.dropPrefix? "impl<".toSubstring).isSome || keywords.any fun k => Source.RowHead.begins row [k]

end Vive.Surface.Frame.Interface
