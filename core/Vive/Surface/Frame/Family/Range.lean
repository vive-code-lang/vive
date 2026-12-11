-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.StaticWord

/-! A range endpoint is a single token, a property or a parenthesized
    static expression. Locate it before introducing the loop binders. -/
namespace Vive.Surface.Frame.Family

/-- A following row can start with a splice after a named selection. -/
def explicitRange (first next : Token) := next.text == ".." && first.line == next.line

namespace Range

/-- Extra tokens following the first one. A property forwarded as a
    single table cell needs evaluation even though its width is one. -/
def extra? (ts : Array Token) (i : Nat) : Option Nat := do
  let t ← ts[i]?
  if t.text == "(" then
    let close ← elementEnd? ts t.line (i+1) [")"]
    return close-i
  if pathCell t.text then return 0
  let dot ← ts[i+1]?
  guard (dot.text == "." && dot.line == t.line)
  let key ← ts[i+2]?
  guard (Identifier.valid key.text && key.line == t.line)
  return 2

def next (ts : Array Token) (i : Nat) := i + (extra? ts i).getD 0 + 1

def dots? (ts : Array Token) (i : Nat) : Option Nat := do
  let t ← ts[i]?
  if t.text == ".." then return i
  let j := next ts i
  guard (ts[j]?.any (explicitRange t))
  return j

/-- Computed endpoints can read the code families visible at this site. -/
def computed (ts : Array Token) (i : Nat) : Bool :=
  (dots? ts i).any fun j => (j != i && (extra? ts i).isSome) || (extra? ts (j+1)).isSome

def value (codes : Codes) (s : Cursor) (size : Nat) : Except String Nat := do
  let site := s.tokens[s.pos]!.toSite
  let ts := s.tokens.extract s.pos (s.pos + size)
  let (n,_) ← StaticWord.atLine (.pure (.ok codes)) s.path (ts.push (site.token "<eof>")) site 0
  return n.toNat

end Range
end Vive.Surface.Frame.Family
