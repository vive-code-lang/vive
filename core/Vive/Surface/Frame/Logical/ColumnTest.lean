-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Column
import Vive.Surface.Syntax.Cursor
import Vive.Analysis.Indexed.Array
import Vive.Analysis.ResultOrder

/-! One common projection and predicate, selected lazily for each
    written operand. The reduction is one parenthesized expression. -/
namespace Vive.Surface.Frame.Logical.ColumnTest
open scoped Vive.Analysis.ResultOrder

def suffix : Parse Nat := do
  let path ← dottedFields identifier ""
  if !path.isEmpty && (← accept "(") then
    expect ")"
  let op ← peek
  if ["==","!=","<","<=",">",">="].contains op.text then
    discard take
    if placeWord (← peek).text then discard (dottedFields identifier (← take).text)
    else
      discard (accept "-")
      discard (number (← take))
  let after ← peek
  if after.text == "?" then syntaxError after "remove '?' because a predicate already propagates refusal"
  if Parser.power after.text > 2 || ["in","[","(","."].contains after.text then
    syntaxError after "parenthesize a complete predicate list before another operator"
  return (← get).pos

structure Selection where
  at_ : Site
  inverted : Bool
  every : Bool
  column : Column

@[inline] def start? (ts : Array Token) (i : Nat) : Option Selection := do
  let t ← ts[i]?
  let neg := t.text == "!"
  let j := if neg then i+1 else i
  let root ← ts[j]?
  guard (root.text == "all" || root.text == "any")
  let col ← Column.read? ts (j+1)
  guard (Column.separated ts (j+1))
  return ⟨t.toSite, neg, (root.text == "all") != neg, col⟩

@[inline] def Selection.append (s : Selection) (test out : Array Token) (i : Nat) (cell : Array Token) :=
  let t := s.at_.token
  let out := if i == 0 then out else out.push (t (if s.every then "&&" else "||"))
  let out := if s.inverted then (out.push (t "!")).push (t "(") else out
  let out := out ++ cell ++ test
  if s.inverted then out.push (t ")") else out

def Selection.emit (s : Selection) (test : Array Token) :=
  (Analysis.Indexed.foldlArray s.column.cells #[s.at_.token "("] (s.append test)).push (s.at_.token ")")

def scan (path : String) (ts : Array Token) (i copied : Nat) (out : Array Token) : Except String (Array Token) := do
  if i < ts.size then
    if let some e := start? ts i then
      let (stop,_) ← suffix.finish {path,tokens := ts,pos := e.column.stop}
      let selected ← if e.column.grouped then do
          let cells ← e.column.cells.mapM fun cell => scan path cell 0 0 #[]
          pure {e with column.cells := cells}
        else pure e
      let more := out ++ ts.extract copied i ++ selected.emit (ts.extract e.column.stop stop)
      scan path ts (max (i+1) stop) stop more
    else scan path ts (i+1) copied out
  else return if copied == 0 then ts else out ++ ts.extract copied ts.size
partial_fixpoint

def expand (path : String) (ts : Array Token) := scan path ts 0 0 #[]

end Vive.Surface.Frame.Logical.ColumnTest
