-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Template

/-! A finite column in a logical statement. Cells keep their authored sites. -/
namespace Vive.Surface

structure Column where
  cells : Array (Array Token)
  stop : Nat
  /-- A computed operand can itself contain a column. -/
  grouped : Bool

namespace Column

def reserved (word : String) :=
  ["if","in","match","spawn","await","move","edit","take"].contains word

def head (t : Token) :=
  (Frame.placeWord t.text && !reserved t.text) || (t.text.front.isDigit && !t.isDecimal)

def member (ts : Array Token) (start i : Nat) : Bool :=
  ts[i]!.text == "." && start < i && Frame.placeWord ts[start]!.text &&
    ts[i+1]?.any (fun t => Frame.placeWord t.text)

/-- These cells preserve receiver spelling without grouping. -/
def simple (cell : Array Token) : Bool := Id.run do
  let t := cell[0]!
  unless head t do return cell.size == 1 && (t.text.splitOn ".").all Frame.placeWord
  for i in [1:cell.size:2] do
    unless member cell 0 i do return false
  return true

@[inline] def separated (ts : Array Token) (i : Nat) : Bool :=
  let item := ts[i]!
  ts[i-1]!.atEnd fun line column => item.line != line || column < item.column

def cut (ts : Array Token) (start i : Nat) (cells : Array (Array Token)) :=
  if start == i then cells else cells.push (ts.extract start i)

def selected (ts : Array Token) (opening : Nat) :=
  opening > 0 && ["each","all","any"].contains ts[opening-1]!.text && separated ts opening &&
    (opening == 1 || ![".","::"].contains ts[opening-2]!.text)

def scan (ts : Array Token) (generated : Bool) (start i : Nat) (cells : Array (Array Token)) : Option Column :=
  if h : i < ts.size then
    let t := ts[i]
    if member ts start i then scan ts generated start (i+2) cells
    else if t.text == "]" then
      let final := cut ts start i cells
      if final.size ≥ 2 then some ⟨final,i+1,generated && final.any (·[0]!.text == "(")⟩ else none
    else if head t && (generated || (start == i || separated ts i)) then
      scan ts generated i (i+1) (cut ts start i cells)
    else if generated && t.text == "(" then do
      let stop ← Frame.elementEnd? ts (i+1) [")"]
      scan ts generated i (max i stop + 1) (cut ts start i cells)
    else none
  else none
termination_by ts.size-i
decreasing_by all_goals omega

/-- Raw columns use whitespace. A generated bracket separates adjacent
    places and permits complete grouped expressions. -/
def read? (ts : Array Token) (opening : Nat) : Option Column := do
  let t ← ts[opening]?
  guard (t.text == "[")
  scan ts t.isDelimiter (opening+1) (opening+1) #[]

end Column
end Vive.Surface
