-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Logical.Calls

/-! Bind catalog lengths and arithmetic placeholders in the lexical scope of the operand. -/
namespace Vive.Surface.Frame.Logical.CodeScope

abbrev Issue := Site × String

inductive Spelling where
  | keep
  | join (word : String) (extra : Nat)

def atPath (path : String) : Except Issue α → Except String α
  | .error (site,msg) => failAt path site "S_SYNTAX" msg
  | .ok result => .ok result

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
  let stop := Calls.through ts.size (fun j => ts[j]!.text != "}") start
  unless stop < ts.size do throw "expected a word expression and a closing '}'"
  match Dimension.integer codes (ts.extract start stop) with
  | .error issue? => throw (issue?.elim "expected constant arithmetic in a computed name" (·.message))
  | .ok (_,n) =>
    unless 0 ≤ n && n < UInt64.size do throw "computed name needs an unsigned word"
    return .join (name ++ toString n) (stop-i)

end Formula

def spell (codes : Codes) (ts : Array Token) (i : Nat) (out : Array Token) (depth := 0) : Except Issue (Array Token) :=
  if h : i+1 < ts.size then
    let t := ts[i]
    match Formula.splice codes ts i with
    | .error msg => .error (t.toSite,msg)
    | .ok .keep => spell codes ts (i+1) (out.push t) (Rows.depthAfter t.text depth)
    | .ok (.join word extra) =>
      if Rows.reaches ts i (i+extra) depth then
        -- The prefix chooses nominal scope. The suffix can belong to
        -- a fragment that never received the assembled caller place.
        let role := if t.text == "{" then .ordinary else TokenRole.rowPlace ts[i+1]!.toSite
        let owner? := if t.text == "{" || !(t.part matches .whole | .grouped _) then none else
          ((ownerAt? codes.fragmentSites t.toSite).bind (·.inputs?)).map (·.definition)
        let part := owner?.elim t.part fun (file,line) => SourcePart.assembled file line t.ordinal
        let computed := {t with text := word,role,part}
        spell codes ts (i+1+extra) (out.push (computed.through ts[i+extra]!)) depth
      else .error (t.toSite,"keep the line break in the computed word inside parentheses")
  else .ok (out.push ts.back!)
termination_by ts.size-i

def resolve (path : String) (codes : Codes) (ts : Array Token) :=
  if Formula.present ts then atPath path (spell codes ts 0 #[]) else .ok ts

end Vive.Surface.Frame.Logical.CodeScope
