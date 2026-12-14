-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls

/-!
The offside rule of the logical EBNF is stated on the located tokens of
`lex`, before expansion of families or statements. A token-bearing
line ends with NEWLINE unless a parenthesized group is open.
Within an explicit static family table only the outer brackets delimit lines.
A deeper first token opens one level, and a return to an earlier column closes
all intervening levels. Layout starts at column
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

private def opens (last : Token) (depth : Nat) : List Token → Bool
  | [] => last.text == "["
  | t :: rest =>
    if depth == 0 && t.line != last.line then last.text == "["
    else opens t (Vive.Surface.Frame.Logical.Rows.depthAfter t.text depth) rest

/-- A declaration continues when its logical line ends in a bracket.
    In a body a bracketed source may also share rows with its items. -/
def tableStart (head : Token) (rest : List Token) :=
  Vive.Surface.Frame.Logical.Calls.literalHeader head rest &&
    (head.column != 1 || opens head 0 rest)

theorem table_bracket (margin : head.column = 1) (h : tableStart head rest) :
    ∃ t ∈ head :: rest, t.text = "[" := by
  have found : opens head 0 rest := by simpa [margin] using (Bool.and_eq_true_iff.mp h).2
  clear h margin
  generalize 0 = depth at found
  induction rest generalizing head depth with
  | nil => exact ⟨head,by simp,beq_iff_eq.mp found⟩
  | cons t ts ih =>
    rw [opens] at found
    split at found
    · exact ⟨head,by simp,beq_iff_eq.mp found⟩
    · obtain ⟨w,mem,mark⟩ := ih _ found
      exact ⟨w,List.mem_cons_of_mem _ mem,mark⟩

/-- Visible boundaries in a bracketed table determine whether
    the opening and closing rows are shared with the items. -/
def boundary (left right : Token) :=
  if left.text == "[" || right.text == "]" then [newline left] else []

inductive Mode where
  | table (depth : Nat)
  | row (depth : Nat)
  deriving DecidableEq

def Mode.complete : Mode → Bool
  | .row 0 => true
  | _ => false

def within (mode : Mode) (t : Token) : Mode :=
  match mode with
  | .table d =>
    if t.text == "[" then .table (d+1)
    else if t.text != "]" then mode
    else if d == 1 then .row 0 else .table (d-1)
  | .row d => .row (Vive.Surface.Frame.Logical.Rows.depthAfter t.text d)

def enter (t : Token) (rest : List Token) : Mode :=
  if tableStart t rest then .table 0 else within (.row 0) t

def gap (mode : Mode) (left right : Token) :=
  if mode = .table 1 then boundary left right else []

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
      (shift : Shift t levels marks next) (after : Rows t next (enter t xs) xs ys) :
      Rows prev levels mode (t :: xs) (newline prev :: (marks ++ t :: ys))

/-- A token list with markers inserted according to the offside rule.
    The input ends just before the lexer's EOF marker. -/
inductive Valid : List Token → List Token → Prop
  | empty : Valid [] []
  | start (ok : marker t = false) (shift : Shift t [1] marks levels) (after : Rows t levels (enter t xs) xs ys) :
      Valid (t :: xs) (marks ++ t :: ys)

end ViveProofs.Grammar.Layout
