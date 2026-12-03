-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Source.Syntax

namespace Vive.Surface.Frame

abbrev CodeGroup := Std.HashMap String Nat

structure Codes where
  direct : Std.HashMap String CodeGroup := {}
  indirect : Option (String → Option CodeGroup) := none
  deriving Inhabited

def Codes.includeDirect (scope provider : Codes) : Codes :=
  {scope with direct := scope.direct.insertMany provider.direct.toList}

def Codes.addMember (family : String) (line : Source.Line) (values : CodeGroup) (member : String) :
    Except String CodeGroup := do
  unless Identifier.valid member do line.problem s!"invalid code '{member}'"
  if values.contains member then line.problem s!"duplicate code '{family}::{member}'"
  return values.insert member values.size

def Codes.addLine (family : String) (values : CodeGroup) (line : Source.Line) : Except String CodeGroup :=
  line.words.foldlM (Codes.addMember family line) values

def Codes.checkHeader (line : Source.Line) (name : String) (options : List String) : Except String Unit := do
  unless Identifier.valid name do line.problem "expected a code family name"
  match options with
  | [] => pure ()
  | ["c",symbol] =>
    unless symbol.startsWith "VIVE_CODES_" && symbol.length > 11 &&
        Identifier.valid symbol && (symbol.splitOn "__").length == 1 do
      line.problem "expected a C macro name starting with VIVE_CODES_"
  | _ => line.problem "expected codes NAME [c VIVE_CODES_NAME]"

/-- Keep the ordered names in the source vocabulary. Only ordinal literals
    enter procedure bodies. -/
def Codes.add (codes : Codes) (d : Source.Declaration) : Except String Codes := do
  let "codes" :: name :: options := d.header.words | return codes
  Codes.checkHeader d.header name options
  let values ← d.body.foldlM (Codes.addLine name) {}
  if values.isEmpty then d.header.problem s!"empty code family '{name}'"
  return {codes with direct := codes.direct.insert name values}

def Codes.qualified? (name : String) : Option (String × String) := do
  guard (name.contains ':')
  let [group,member] := name.splitOn "::" | none
  guard (Identifier.valid group && Identifier.valid member)
  return (group,member)

/-- A qualified family argument is one token. A written name has two colons.
    The last component counts the additional tokens consumed. -/
def Codes.codeAt? (name : String) (tokens : Array Token) (i : Nat) : Option (String × String × Nat) := do
  if let some (group,member) := Codes.qualified? name then return (group,member,0)
  guard (tokens[i+1]?.any (·.text == ":") && tokens[i+2]?.any (·.text == ":"))
  return (name,(← tokens[i+3]?).text,3)

def Codes.resolve (codes : Codes) (path : String) (tokens : Array Token) : Except String (Array Token) :=
  go 0 #[]
where
  go (i : Nat) (result : Array Token) : Except String (Array Token) := do
    if h : i < tokens.size then
      let token := tokens[i]
      if let some (name,member,extra) := Codes.codeAt? token.text tokens i then
        let group := codes.direct[name]? <|> codes.indirect.bind (· name)
        let some value := group.bind (fun values => values[member]?)
          | failAt path token.toSite "S_SYNTAX" s!"unknown code '{name}::{member}'"
        go (i+1+extra) (result.push {token with text := toString value})
      else go (i+1) (result.push token)
    else return result
  termination_by tokens.size - i

end Vive.Surface.Frame
