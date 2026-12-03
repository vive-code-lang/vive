-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Source.Syntax
import Vive.Core.WordLiteral

namespace Vive.Surface.Frame

structure CodeGroup where
  byName : Std.HashMap String Nat
  members : Array (String × Nat)
  deriving Inhabited

def CodeGroup.read (header : Source.Line) (body : Array Source.Line) : Except String CodeGroup := do
  let name := header.words[1]!
  let mut byName : Std.HashMap String Nat := {}
  let mut members := #[]
  let mut seen : Std.HashSet Nat := {}
  let mut next := 0
  for line in body do
    for token in line.words do
      let (member,value) ← if token.contains '=' then do
        let [member,raw] := token.splitOn "=" | line.problem s!"invalid code '{token}'"
        let some n ← (Core.wordLiteral? raw).mapError (line.location ++ ": " ++ ·)
          | line.problem s!"expected a word value for '{member}'"
        pure (member,n.toNat)
      else pure (token,next)
      unless Identifier.valid member do line.problem s!"invalid code '{member}'"
      if byName.contains member then line.problem s!"duplicate code '{name}::{member}'"
      if value ≥ 2^64 then line.problem s!"code '{member}' exceeds a word"
      if seen.contains value then line.problem s!"duplicate value {value} in '{name}'"
      byName := byName.insert member value
      members := members.push (member,value)
      seen := seen.insert value
      next := value + 1
  if members.isEmpty then header.problem s!"empty code family '{name}'"
  return {byName, members}

/-- Export resolved values so clients need no numbering rules. -/
def CodeGroup.header (group : CodeGroup) (d : Source.Declaration) : Source.Declaration :=
  if !(d.body.any fun row => row.words.any (·.contains '=')) then d else Id.run do
    let mut i := 0
    let mut body := #[]
    for row in d.body do
      let stop := i + row.words.length
      let members := (group.members.extract i stop).toList.map fun (name,n) => s!"{name}={n}"
      body := body.push {row with content := .text members}
      i := stop
    return {d with body}

structure Codes where
  direct : Std.HashMap String CodeGroup := {}
  indirect : Option (String → Option CodeGroup) := none
  deriving Inhabited

def Codes.includeDirect (scope provider : Codes) : Codes :=
  {scope with direct := scope.direct.insertMany provider.direct.toList}

/-- Keep the ordered names in the source vocabulary. Only ordinal literals
    enter procedure bodies. -/
def Codes.declare (codes : Codes) (d : Source.Declaration) : Except String (Codes × CodeGroup) := do
  let "codes" :: name :: options := d.header.words | d.header.problem "expected a code family name"
  unless Identifier.valid name do d.header.problem "expected a code family name"
  match options with
  | [] => pure ()
  | ["c",symbol] =>
    unless symbol.startsWith "VIVE_CODES_" && symbol.length > 11 &&
        Identifier.valid symbol && (symbol.splitOn "__").length == 1 do
      d.header.problem "expected a C macro name starting with VIVE_CODES_"
  | _ => d.header.problem "expected codes NAME [c VIVE_CODES_NAME]"
  let group ← CodeGroup.read d.header d.body
  return ({codes with direct := codes.direct.insert name group},group)

def Codes.add (codes : Codes) (d : Source.Declaration) : Except String Codes := do
  if d.header.words.head? == some "codes" then return (← codes.declare d).1
  return codes

def Codes.qualified? (name : String) : Option (String × String) := do
  guard (name.contains ':')
  let [group,member] := name.splitOn "::" | none
  guard (Identifier.valid group && (Identifier.valid member || member == "*"))
  return (group,member)

/-- A qualified family argument is one token. A written name has two colons.
    The last component counts the additional tokens consumed. -/
def Codes.codeAt? (name : String) (tokens : Array Token) (i : Nat) : Option (String × String × Nat) := do
  if let some (group,member) := Codes.qualified? name then return (group,member,0)
  guard (tokens[i+1]?.any (·.text == ":") && tokens[i+2]?.any (·.text == ":"))
  return (name,(← tokens[i+3]?).text,3)

/-- Unique consecutive values need only one range. Otherwise retain source order. -/
private def CodeGroup.membership (group : CodeGroup) (site : Site) : Array Token := Id.run do
  let values := group.members.map Prod.snd
  let lo := values.foldl min values[0]!
  let hi := values.foldl max lo + 1
  if hi - lo == values.size && hi < 2^64 then
    return #[site.token (toString lo),site.token "..",site.token (toString hi)]
  let entries := List.intersperse "," (values.toList.map toString)
  return (("[" :: entries ++ ["]"]).map site.token).toArray

def Codes.resolve (codes : Codes) (path : String) (tokens : Array Token) : Except String (Array Token) := do
  let mut result : Array Token := #[]
  let mut i := 0
  while h : i < tokens.size do
    let token := tokens[i]
    if let some (name,member,after) := codeAt? tokens i then
      let some group := codes.direct[name]? <|> codes.indirect.bind (· name)
        | failAt path token.toSite "S_SYNTAX" s!"unknown code '{name}::{member}'"
      if member == "*" then
        unless result.back?.any (·.text == "in") do
          failAt path token.toSite "S_SYNTAX" "use a whole code family after 'in'"
        result := result ++ group.membership token.toSite
      else
        let some value := group.byName[member]?
          | failAt path token.toSite "S_SYNTAX" s!"unknown code '{name}::{member}'"
        result := result.push {token with text := toString value}
      i := after
    else
      result := result.push token
      i := i+1
  return result

end Vive.Surface.Frame
