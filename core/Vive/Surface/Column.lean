-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer
import Vive.Surface.Frame.Family.Private

/-! A finite column in a logical statement. Cells keep their authored sites. -/
namespace Vive.Surface

structure Column where
  cells : Array (Array Token)
  stop : Nat

namespace Column

def reserved (word : String) :=
  ["if","in","match","spawn","await","move","edit","take"].contains word

def head (t : Token) :=
  (Frame.placeName t.text && !reserved t.text) || (t.text.front.isDigit && !t.isDecimal)

def member (ts : Array Token) (start i : Nat) : Bool :=
  ts[i]!.text == "." && start < i && Frame.placeName ts[start]!.text &&
    ts[i+1]?.any (fun t => Identifier.valid t.text)

@[inline] def separated (ts : Array Token) (i : Nat) : Bool :=
  let prev := ts[i-1]!
  let item := ts[i]!
  item.line != prev.line || prev.endColumn < item.column

def cut (ts : Array Token) (start i : Nat) (cells : Array (Array Token)) :=
  if start == i then cells else cells.push (ts.extract start i)

def scan (ts : Array Token) (start i : Nat) (cells : Array (Array Token)) : Option Column :=
  if h : i < ts.size then
    let t := ts[i]
    if member ts start i then scan ts start (i+2) cells
    else if t.text == "]" then
      let final := cut ts start i cells
      if final.size ≥ 2 then some ⟨final,i+1⟩ else none
    else if head t && (start == i || separated ts i) then
      scan ts i (i+1) (cut ts start i cells)
    else none
  else none
termination_by ts.size-i

/-- Starting at the bracket, read at least two unsigned literals or
    named places with field selectors. Keep exact token slices. -/
def read? (ts : Array Token) (opening : Nat) : Option Column := do
  let t ← ts[opening]?
  guard (t.text == "[")
  scan ts (opening+1) (opening+1) #[]

end Column
end Vive.Surface
