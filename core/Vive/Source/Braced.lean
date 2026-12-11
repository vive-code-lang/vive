-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LineLexer
import Vive.Source.Rows
import Vive.Surface.Lexer

/-! A Surface body inside a physical Core procedure. The opening
    keyword uses Core whitespace. From the opening brace to its mate,
    the selected Surface lexer determines which braces are visible.
    A subsequent Core row containing only end closes the procedure. -/
namespace Vive.Source.Braced

def starts (s : Substring) := match s.trimLeft.dropPrefix? "surface".toSubstring with
  | some rest => !rest.isEmpty && rest.front.isWhitespace
  | none => false

def nest (depth : Nat) : Option String → Nat
  | some "{" => depth+1
  | some "}" => depth-1
  | _ => depth

structure Point where
  byte : Nat
  site : Surface.Site

/-- The position immediately after the matching visible brace. -/
def close (source path : String) (mixed : Bool) (pos line column depth : Nat) :
    Except String (Option Point) :=
  if depth == 0 then .ok (some ⟨pos,.atPosition line column⟩)
  else if inside : pos < source.utf8ByteSize then
    Surface.Lexer.scanStep source path mixed pos line column inside fun i l c spelling =>
      close source path mixed i.val l c (nest depth spelling)
  else .ok none
termination_by source.utf8ByteSize - pos
decreasing_by have := i.property; omega

def marker (source : String) (pos line column : Nat) : Option Rows.Row :=
  if column == 1 then
    let r : Rows.Row := ⟨line,source,⟨pos⟩,⟨lineEnd source pos⟩⟩
    if lineTokens r.slice == ["end"] then some r else none
  else none

/-- Resume Core after the braced body. Allow both kinds of comment
    between the closing brace and the first standalone end row. -/
def following (source path : String) (pos line column : Nat) : Except String (Option Rows.Row) :=
  if inside : pos < source.utf8ByteSize then
    match marker source pos line column with
    | some r => .ok (some r)
    | none =>
      Surface.Lexer.scanStep source path true pos line column inside fun i l c spelling =>
        match spelling with
        | some t => Surface.failAt path (.atPosition line column) "S_SYNTAX" s!"expected 'end' after Surface body, found '{t}'"
        | none => following source path i.val l c
  else .ok none
termination_by source.utf8ByteSize - pos
decreasing_by have := i.property; omega

def ending (first : Rows.Row) (path : String) (mixed : Bool) : Except String (Option (Rows.Row × String)) := do
  let source := first.slice.str
  let start := first.after.byte
  let some at_ ← close source path mixed start (first.number+1) 1 1 | return none
  let some last ← following source path at_.byte at_.site.line at_.site.column | return none
  return some (last,"{\n" ++ source.extract ⟨start⟩ ⟨at_.byte⟩)

end Vive.Source.Braced
