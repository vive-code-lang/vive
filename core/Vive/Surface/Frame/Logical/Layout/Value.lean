-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Frame.Logical.Rows

/-! Only the direct arms of a value match have an inline result. Indented
    statement bodies choose their own transfer, including nested matches. -/
namespace Vive.Surface.Frame.Logical.Layout

private def payload? (line : Array Token) : Option Nat := do
  let arrow ← Line.arrow line
  let body ← line[arrow+1]?
  guard (!Line.transfers.contains body.text)
  return arrow+1

private def positions (ts : Array Token) (i : Nat) (levels : List Nat) (found : Std.HashSet Nat) :
    Std.HashSet Nat :=
  if live : i+1 < ts.size then
    let head := ts[i]
    let levels := levels.dropWhile (· > head.column)
    if ["{","}","\n"].contains head.text then positions ts (i+1) levels found
    else
      let stop := Rows.stop ts i
      have _next := Rows.advance (ts:=ts) (i:=i) (limit:=ts.size-1) (by omega) (by omega)
      let line := ts.extract i stop
      let payload := if levels.head? == some head.column then payload? line else none
      let found := payload.elim found (fun at_ => found.insert (i+at_))
      let next := ts[stop]!.column
      let levels := if next > head.column && Line.valueHeader line then next :: levels else levels
      positions ts stop levels found
  else found
termination_by ts.size-i
decreasing_by all_goals omega

def insertYields (ts : Array Token) (sites : Std.HashSet Nat) (i : Nat) (out : Array Token) : Array Token :=
  if live : i+1 < ts.size then
    let t := ts[i]
    let out := if sites.contains i then out.push (t.toSite.token "yield") else out
    insertYields ts sites (i+1) (out.push t)
  else out.push ts.back!
termination_by ts.size-i

def valueArms (ts : Array Token) :=
  if ts.any (·.text == "match") then
    let sites := positions ts 0 [] {}
    if sites.isEmpty then ts else insertYields ts sites 0 (Array.mkEmpty (ts.size+sites.size))
  else ts

end Vive.Surface.Frame.Logical.Layout
