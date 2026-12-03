-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Source.Syntax

namespace Vive.Surface.Frame

abbrev Codes := Std.HashMap String (Std.HashMap String Nat)

abbrev Ordinals := Std.HashMap String Nat

def Codes.addMember (family : String) (line : Source.Line) (values : Ordinals) (member : String) :
    Except String Ordinals := do
  unless Identifier.valid member do line.problem s!"invalid code '{member}'"
  if values.contains member then line.problem s!"duplicate code '{family}::{member}'"
  return values.insert member values.size

def Codes.addLine (family : String) (values : Ordinals) (line : Source.Line) : Except String Ordinals :=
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
  return codes.insert name values

def Codes.resolve (codes : Codes) (path : String) (tokens : Array Token) : Except String (Array Token) := do
  if codes.isEmpty then return tokens
  go 0 #[]
where
  go (i : Nat) (result : Array Token) : Except String (Array Token) := do
    if h : i < tokens.size then
      let token := tokens[i]
      if tokens[i+1]?.any (·.text == ":") && tokens[i+2]?.any (·.text == ":") then
        let member := tokens[i+3]?.map (·.text) |>.getD ""
        let some value := codes[token.text]?.bind (fun values => values[member]?)
          | failAt path token.toSite "S_SYNTAX" s!"unknown code '{token.text}::{member}'"
        go (i+4) (result.push {token with text := toString value})
      else go (i+1) (result.push token)
    else return result
  termination_by tokens.size - i

end Vive.Surface.Frame
