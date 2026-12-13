-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.StaticWord

/-! A range endpoint is a single token, a selected name or a parenthesized
    static expression. Locate it before introducing the loop binders. -/
namespace Vive.Surface.Frame.Family

def rangeMark (t : Token) := t.text == ".." || t.text == "..="

/-- A following row can start with a splice after a named selection. -/
def explicitRange (last next : Token) := rangeMark next && last.line == next.line

namespace Range

/-- Return the position of the last selected member. A code qualifier
    occupies two colon tokens. Its unsigned column can follow a dot. -/
def memberEnd? (ts : Array Token) (line i : Nat) : Option Nat :=
  if h : i < ts.size then
    let sep := ts[i]
    let pair := sep.text == ":" && ts[i+1]?.any (fun t => t.line == line && t.text == ":")
    let k := i+1+pair.toNat
    if sep.line == line && (sep.text == "." || pair) &&
        ts[k]?.any (fun t => t.line == line && (Identifier.valid t.text || t.text.contains '{')) then
      some ((memberEnd? ts line (k+1)).getD k)
    else none
  else none
termination_by ts.size-i
decreasing_by omega

/-- Extra tokens following the first one. A selector forwarded as a
    single table cell needs evaluation even though its width is one. -/
def extra? (ts : Array Token) (i : Nat) : Option Nat := do
  let t ← ts[i]?
  if t.text == "(" then
    let close ← elementEnd? ts t.line (i+1) [")"]
    return close-i
  if let some last := memberEnd? ts t.line (i+1) then return last-i
  if operandCell t.text || t.text.contains ':' then return 0
  none

def next (ts : Array Token) (i : Nat) := i + (extra? ts i).getD 0 + 1

def dots? (ts : Array Token) (i : Nat) : Option Nat := do
  let t ← ts[i]?
  if rangeMark t then return i
  let j := next ts i
  guard (ts[j]?.any (explicitRange ts[j-1]!))
  return j

/-- Computed endpoints can read the code families visible at this site. -/
def computed (ts : Array Token) (i : Nat) : Bool :=
  (dots? ts i).any fun j => (j != i && (extra? ts i).isSome) || (extra? ts (j+1)).isSome

def value (codes : Codes) (s : Cursor) (size : Nat) : Except String Nat := do
  let site := s.tokens[s.pos]!.toSite
  let ts := s.tokens.extract s.pos (s.pos + size)
  let (n,_) ← StaticWord.atLine (.pure (.ok codes)) s.path (ts.push (site.token "<eof>")) site 0
  if n.number < 0 then failAt s.path site "S_SYNTAX" "negative static range bound"
  else return n.number.toNat

end Range
end Vive.Surface.Frame.Family
