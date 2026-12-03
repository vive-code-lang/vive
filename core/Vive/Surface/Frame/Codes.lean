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

/-- Keep the ordered names in the source vocabulary. Only ordinal literals
    enter procedure bodies. -/
def Codes.add (codes : Codes) (d : Source.Declaration) : Except String Codes := do
  let "codes" :: name :: options := d.header.words | return codes
  unless Identifier.valid name do d.header.problem "expected a code family name"
  match options with
  | [] => pure ()
  | ["c",symbol] =>
    unless symbol.startsWith "VIVE_CODES_" && symbol.length > 11 &&
        Identifier.valid symbol && (symbol.splitOn "__").length == 1 do
      d.header.problem "expected a C macro name starting with VIVE_CODES_"
  | _ => d.header.problem "expected codes NAME [c VIVE_CODES_NAME]"
  let mut values : Std.HashMap String Nat := {}
  for line in d.body do
    for member in line.words do
      unless Identifier.valid member do line.problem s!"invalid code '{member}'"
      if values.contains member then line.problem s!"duplicate code '{name}::{member}'"
      values := values.insert member values.size
  if values.isEmpty then d.header.problem s!"empty code family '{name}'"
  return {codes with direct := codes.direct.insert name values}

/-- Join adjacent pieces of a code name after the static row has supplied
    the values inside braces. A qualified row argument is already one token. -/
private def codeAt? (tokens : Array Token) (i : Nat) : Option (String × String × Nat) := do
  let name := tokens[i]!.text
  if name.contains ':' then
    let [group,member] := name.splitOn "::" | none
    guard (Identifier.valid group)
    return (group,member,i+1)
  guard (tokens[i+1]?.any (·.text == ":") && tokens[i+2]?.any (·.text == ":"))
  let mut j := i+3
  let mut member := ""
  repeat
    let t ← tokens[j]?
    if t.text == "{" && tokens[j+2]?.any (·.text == "}") then
      member := member ++ tokens[j+1]!.text
      j := j+3
    else
      member := member ++ t.text
      j := j+1
    let prev := tokens[j-1]!
    unless tokens[j]?.any (fun next => next.line == prev.line &&
        next.column == prev.column + prev.text.length &&
        (next.text == "{" || (prev.text == "}" && Identifier.valid next.text))) do break
  return (name,member,j)

def Codes.resolve (codes : Codes) (path : String) (tokens : Array Token) : Except String (Array Token) := do
  let mut result := #[]
  let mut i := 0
  while h : i < tokens.size do
    let token := tokens[i]
    if let some (name,member,after) := codeAt? tokens i then
      let group := codes.direct[name]? <|> codes.indirect.bind (· name)
      let some value := group.bind (fun values => values[member]?)
        | failAt path token.toSite "S_SYNTAX" s!"unknown code '{name}::{member}'"
      result := result.push {token with text := toString value}
      i := after
    else
      result := result.push token
      i := i+1
  return result

end Vive.Surface.Frame
