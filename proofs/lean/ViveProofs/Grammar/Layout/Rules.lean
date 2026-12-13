-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls

/-!
The offside rule of the logical EBNF is stated on the located tokens of
`lexMixed`, before expansion of families or statements. A token-bearing
line ends with NEWLINE unless an import list or an indented operand is open. Within an explicit static family table only
the opening and closing brackets delimit lines. A deeper first token opens one
level, and a return to an earlier column closes all intervening
levels. Layout starts at column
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

/-- At the margin the declaration reader continues only when its
    opening line ends in a bracket. Within a body the reader takes
    the full token prefix, including across physical lines. -/
def tableStart (head : Token) (rest : List Token) :=
  Vive.Surface.Frame.Logical.Calls.literalHeader head rest &&
    (head.column != 1 || (rest.takeWhile (fun (t : Token) => t.line == head.line)).getLast?.any (fun (t : Token) => t.text == "["))

/-- Visible boundaries in a bracketed table determine whether
    the opening and closing rows are shared with the items. -/
def boundary (left right : Token) :=
  if left.text == "[" || right.text == "]" then [newline left] else []

inductive Mode where
  | table
  | single
  | row (depth : Nat)
  deriving DecidableEq

def Mode.complete : Mode → Bool
  | .single | .row 0 => true
  | _ => false

def within (mode : Mode) (t : Token) : Mode :=
  match mode with
  | .table => if t.text == "]" then .row 0 else .table
  | .single => .single
  | .row d => .row (Vive.Surface.Frame.Logical.Rows.depthAfter t.text d)

def enter (levels : List Nat) (t : Token) (rest : List Token) : Mode :=
  if tableStart t rest then .table else
  let imports := t.text == "import" || (t.text == "pub" && rest.head?.any (·.text == "import"))
  if levels == [1] && !imports then .single else within (.row 0) t

def gap (mode : Mode) (left right : Token) :=
  if mode = .table then boundary left right else []

/-- A family table keeps the physical breaks at its brackets. The
    first row after the table resumes at the header's indentation. -/
inductive Rows : Token → List Nat → Mode → List Token → List Token → Prop
  | done : Rows prev levels mode [] (newline prev :: List.replicate (levels.length-1) (dedent prev))
  | same (ok : marker t = false) (line : prev.line = t.line)
      (after : Rows t levels (within mode t) xs ys) :
      Rows prev levels mode (t :: xs) (t :: ys)
  | continued (ok : marker t = false) (later : prev.line < t.line) (inside : ¬Mode.complete mode)
      (after : Rows t levels (within mode t) xs ys) :
      Rows prev levels mode (t :: xs) (gap mode prev t ++ t :: ys)
  | next (ok : marker t = false) (later : prev.line < t.line) (outside : Mode.complete mode)
      (shift : Shift t levels marks next) (after : Rows t next (enter next t xs) xs ys) :
      Rows prev levels mode (t :: xs) (newline prev :: (marks ++ t :: ys))

/-- A token list with markers inserted according to the offside rule.
    The input ends just before the lexer's EOF marker. -/
inductive Valid : List Token → List Token → Prop
  | empty : Valid [] []
  | start (ok : marker t = false) (shift : Shift t [1] marks levels) (after : Rows t levels (enter levels t xs) xs ys) :
      Valid (t :: xs) (marks ++ t :: ys)

end ViveProofs.Grammar.Layout
