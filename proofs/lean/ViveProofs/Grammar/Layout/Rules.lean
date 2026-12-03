-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

/-!
The offside rule of the logical EBNF is stated on the located tokens of
`lexMixed`, before expansion of families or statements. A token-bearing
line ends with NEWLINE. A deeper first token opens one level. A return to
an earlier column closes all intervening levels. Layout starts at column
one and closes any remaining levels after the last line. Blank lines and
comments are handled by the lexer.
-/

namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

def newline (t : Token) := t.toSite.token "<newline>"
def indent (t : Token) := t.toSite.token "<indent>"
def dedent (t : Token) := t.toSite.token "<dedent>"

def marker (t : Token) : Bool :=
  t.text == "<newline>" || t.text == "<indent>" || t.text == "<dedent>"

/-- A dedent must finish at an existing level. -/
inductive Dedents (col : Nat) : List Nat → Nat → List Nat → Prop
  | here : Dedents col (col :: tail) 0 (col :: tail)
  | pop (above : col < n) (rest : Dedents col tail k out) :
      Dedents col (n :: tail) (k+1) out

/-- Leading markers on a line depend only on its first token's column
    and the columns of the enclosing blocks. -/
inductive Shift (t : Token) : List Nat → List Token → List Nat → Prop
  | deeper (h : n < t.column) : Shift t (n :: tail) [indent t] (t.column :: n :: tail)
  | align (d : Dedents t.column levels k out) :
      Shift t levels (List.replicate k (dedent t)) out

/-- Layout of the remaining tokens after `prev`. -/
inductive Rows : Token → List Nat → List Token → List Token → Prop
  | done : Rows prev levels [] (newline prev :: List.replicate (levels.length-1) (dedent prev))
  | same (ok : marker t = false) (line : prev.line = t.line) (after : Rows t levels xs ys) :
      Rows prev levels (t :: xs) (t :: ys)
  | next (ok : marker t = false) (later : prev.line < t.line) (shift : Shift t levels marks next)
      (after : Rows t next xs ys) : Rows prev levels (t :: xs) (newline prev :: (marks ++ t :: ys))

/-- A token list with markers inserted according to the offside rule.
    The input ends just before the lexer's EOF marker. -/
inductive Valid : List Token → List Token → Prop
  | empty : Valid [] []
  | start (ok : marker t = false) (shift : Shift t [1] marks levels) (after : Rows t levels xs ys) :
      Valid (t :: xs) (marks ++ t :: ys)

end ViveProofs.Grammar.Layout
