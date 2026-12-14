-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

namespace Vive.Surface.Frame.Substitution

/-- The raw source scanner sees the two characters of a range or
    code qualifier separately. Only a single dot or a colon pair
    selects a member. -/
inductive Qualifier where
  | bare | dot | colon | code | attached | procedure | declaration | name | gap | selector
  deriving BEq

@[inline] def procedureHead (s : String) := s == "fn" || s == "proc" || s == "signature"

def Qualifier.embedded (q : Qualifier) := q matches .attached | .procedure | .name

@[inline] def Qualifier.headerName (q : Qualifier) := q matches .declaration | .selector

/-- Before the inputs, a colon can follow the name, a generic parameter
    or a signature selector. Whitespace can separate any of those terms.
    Specialize on the word reader to avoid duplicating the scanner's
    continuation at every qualifier branch. -/
@[specialize] def Qualifier.after (q : Qualifier) (c : Char) (word : Unit → String) : Qualifier :=
  let head := q matches .name | .gap
  if c == '.' then if q matches .dot then .bare else .dot
  else if c == ':' then
    if q matches .colon | .selector then .code
    else if head || (q matches .procedure | .declaration) then .selector else .colon
  else if head && (c == '<' || c == ',') then .declaration
  else if head && (c == '>' || c.isWhitespace) then .gap
  else if c.isWhitespace then
    match q with
    | .procedure => .declaration
    | .attached => .bare
    | _ => q
  else if (q.headerName || (q matches .name)) && (c.isAlphanum || c == '_' || c == '{' || c == '`') then .name
  else if (q matches .gap) && c == 'c' && word () == "cold" then .name
  else if (c == 'f' || c == 'p' || c == 's') && procedureHead (word ()) then .procedure
  else if c.isAlpha || c == '_' || c == '{' then .attached else .bare

/-- A family can supply the declaration keyword itself. -/
@[inline] def Qualifier.replaced (q : Qualifier) (value : String) :=
  if (q matches .attached) && procedureHead value then .procedure else q

/-- A single colon marks a name. A code qualifier or initializer
    marker belongs to the surrounding expression. -/
def labelAt (s : String) (i : String.Pos) : Bool :=
  if _h : i.byteIdx < s.utf8ByteSize then
    let c := s.get i
    if c == ':' then
      let next := s.get (s.next i)
      !(next == ':') && !(next == '=')
    else if c.isWhitespace then labelAt s (s.next i)
    else false
  else false
termination_by s.utf8ByteSize-i.byteIdx
decreasing_by exact Nat.sub_lt_sub_left _h (s.lt_next i)

/-- Inside a group, a selector still governs the next name after
    intervening physical rows with no visible tokens. -/
def previousToken? (rows : Array String) : Nat → Option (Nat × Token)
  | 0 => none
  | i+1 =>
    match lex "" rows[i]! 1 with
    | .error _ => none
    | .ok ts =>
      match ts.pop.back? with
      | none => previousToken? rows i
      | some t => some (i,t)

def Qualifier.previous : Option (Nat × Token) → Qualifier
  | some (_,t) => if t.text == "." then .dot else if t.text == "::" then .code else .bare
  | none => .bare

end Vive.Surface.Frame.Substitution
