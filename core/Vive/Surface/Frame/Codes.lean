-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Source.Syntax

namespace Vive.Surface.Frame

abbrev Codes := Std.HashMap String (Std.HashMap String Nat)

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
  return codes.insert name values

def Codes.resolve (codes : Codes) (path : String) (tokens : Array Token) : Except String (Array Token) := do
  if codes.isEmpty then return tokens
  let mut result := #[]
  let mut i := 0
  while h : i < tokens.size do
    let token := tokens[i]
    if tokens[i+1]?.any (·.text == ":") && tokens[i+2]?.any (·.text == ":") then
      let member := tokens[i+3]?.map (·.text) |>.getD ""
      let some value := codes[token.text]?.bind (fun values => values[member]?)
        | failAt path token.toSite "S_SYNTAX" s!"unknown code '{token.text}::{member}'"
      result := result.push {token with text := toString value}
      i := i+4
    else
      result := result.push token
      i := i+1
  return result

end Vive.Surface.Frame
