-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Surface.Frame.Family.Binding

/-! Expand inline static selectors into ordered operands. -/
namespace Vive.Surface.Frame.Logical.Static
namespace Elements

/-- Group an expression to preserve precedence. A column can use a
    place directly so a shared suffix still identifies the receiver. -/
def append (opening : Token) (out item : Array Token) : Array Token :=
  if opening.isDelimiter && Column.simple item then out ++ item else
  let next := if out.isEmpty || opening.isDelimiter then out else out.push (opening.toSite.token ",")
  ((next.push opening) ++ item).push (opening.toSite.token ")")

def emit (opening : Token) (f : Family) (body : Array Token) (sources : Array RowOrigin) : Array Token :=
  let template := rowTemplate body
  Analysis.Indexed.foldlArray f.rows #[] fun out i row =>
    append opening out (bindRow f (row,i) template sources)

def read (tables : Family.Scope) (path : String) (ts : Array Token) (i : Nat)
    (close : String) : Except String (Family × Nat × Nat) := do
  let (f,c) ← Pass.finish (familyHeader (some tables)) {path,tokens:=ts,pos:=i}
  let site := ts[i]!.toSite
  let arrow := ts[c.pos]!
  unless arrow.text == "=>" do
    failAt path site "S_SYNTAX" "expected => after static element selection"
  let first := c.pos+1
  let some stop := elementEnd? ts first [close] |
    failAt path site "S_SYNTAX" s!"expected {close} after the static element"
  unless first < stop do failAt path site "S_SYNTAX" "expected a static element expression"
  return (f,first,stop)

def walk (tables : Family.Scope) (path : String) (ts : Array Token) (i : Nat)
    (acc : Array Token) : Except String (Array Token) := do
  if live : i+1 < ts.size then
    match elementClose? ts (i+1) with
    | none => walk tables path ts (i+1) (acc.push ts[i])
    | some close =>
      let (f,first,stop) ← read tables path ts (i+1) close
      let site := ts[i+1].toSite
      let column := close == "]" && Column.selected ts i
      if column && f.rows.size < 2 then
        failAt path site "S_SYNTAX" "expected at least two selected column operands"
      let opening := if column then site.delimiter "(" else site.token "("
      let cells := emit opening f (ts.extract first stop) tables.sites
      let bracket := if column then ts[i].toSite.delimiter "[" else ts[i]
      walk tables path ts (max (i+1) stop) (acc.push bracket ++ cells)
  else return acc
termination_by ts.size-i
decreasing_by all_goals omega

/-- A literal field called `static` does not start a selection. -/
def pending (ts : Array Token) (i := 0) : Bool :=
  if h : i+1 < ts.size then
    (ts[i].text == "static" && (elementClose? ts i).isSome) || pending ts (i+1)
  else false
termination_by ts.size-i

/-- Each pass substitutes the outer selection before reading any
    selector in its body. Sibling selections share a pass. -/
def layers (tables : Family.Scope) (path : String) : Nat → Array Token → Except String (Array Token)
  | 0, ts => .ok ts
  | n+1, ts => do
    if pending ts then
      let next ← walk tables path (ts.push (ts.back!.toSite.token "<eof>")) 0 #[]
      layers tables path n next
    else return ts

/-- Every nested operand comes from a shorter span of the authored row.
    Reading the row here keeps its enclosing bindings in scope. -/
def row (tables : Family.Scope) (path : String) (ts : Array Token) :=
  layers tables path ts.size ts

end Elements
end Vive.Surface.Frame.Logical.Static
