-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Logical.SetList

/-! Bind catalog lengths and arithmetic placeholders in the lexical scope of the operand. -/
namespace Vive.Surface.Frame.Logical.CodeScope

abbrev Issue := Site × String

/-- A selected name can refer to a code family or a static table. -/
def withTypes (codes : Codes) (names : TypeNames) : Codes :=
  if names.isEmpty || (codes.direct.isEmpty && codes.indirect.isNone && codes.staticTables.isEmpty) then codes else
  let lookup := fun name => codes.indirect.bind (· name) <|> (names.lookup? name).bind codes.group?
  let rows := fun name => codes.inheritedRows? name <|> (names.lookup? name).bind codes.namedRows?
  {codes with indirect := some lookup,inheritedRows? := rows}

inductive Spelling where
  | keep
  | comma
  | join (word : String) (extra : Nat)

@[specialize] def spell (edit : Nat → Except String Spelling)
    (ts : Array Token) (i : Nat) (out : Array Token) (depth := 0) : Except Issue (Array Token) :=
  if h : i+1 < ts.size then
    let t := ts[i]
    match edit i with
    | .error msg => .error (t.toSite,msg)
    | .ok .keep => spell edit ts (i+1) (out.push t) (Rows.depthAfter t.text depth)
    | .ok .comma => spell edit ts (i+1) ((out.push (t.toSite.token ",")).push t) (Rows.depthAfter t.text depth)
    | .ok (.join word extra) =>
      if Rows.reaches ts i (i+extra) depth then
        let computed := {t with text := word,role := .ordinary}
        spell edit ts (i+1+extra) (out.push (computed.through ts[i+extra]!)) depth
      else .error (t.toSite,"keep the line break in the computed word inside parentheses")
  else .ok (out.push ts.back!)
termination_by ts.size-i

def atPath (path : String) : Except Issue α → Except String α
  | .error (site,msg) => failAt path site "S_SYNTAX" msg
  | .ok result => .ok result

@[specialize] def apply (path : String) (ts : Array Token) (active : Bool)
    (edit : Nat → Except String Spelling) : Except String (Array Token) :=
  if !active || ts.isEmpty then .ok ts else atPath path (spell edit ts 0 #[])

def prepare (path : String) (ts : Array Token) :=
  let marks := SetList.commas ts
  apply path ts (!marks.isEmpty) fun i => if marks.contains i then .ok .comma else .ok .keep

namespace Formula

@[inline] def opener (ts : Array Token) (i : Nat) :=
  if h : i+1 < ts.size then
    Rows.singleByte ts[i].text == Lexer.ascii '{' && Rows.singleByte ts[i+1].text == Lexer.ascii '(' && Template.adjacent ts i
  else false

def present (ts : Array Token) : Bool := Id.run do
  for i in [:ts.size] do
    if opener ts i then return true
  return false

def head? (ts : Array Token) (i : Nat) : Option (String × Nat) :=
  if opener ts i then some ("",i+1)
  else if opener ts (i+1) && Template.adjacent ts i && Identifier.valid ts[i]!.text then
    some (ts[i]!.text,i+2)
  else none

/-- Translate an arithmetic placeholder after static substitution. A name
    immediately before its opening brace receives the decimal suffix. -/
def splice (codes : Codes) (ts : Array Token) (i : Nat) : Except String Spelling := do
  let some (name,start) := head? ts i | return .keep
  let read := expression <* expect "}"
  let .ok (e,s) := read.finish {path := "",tokens := ts,pos := start} |
    throw "expected a word expression and a closing '}'"
  let some w := Dimension.fold (Dimension.length? codes) e | throw "expected constant arithmetic in a computed name"
  unless 0 ≤ w && w < UInt64.size do throw "computed name needs an unsigned word"
  return .join (name ++ toString w) (s.pos-(i+1))

end Formula

def resolve (path : String) (codes : Codes) (ts : Array Token) :=
  apply path ts (Formula.present ts) (Formula.splice codes ts)

end Vive.Surface.Frame.Logical.CodeScope
