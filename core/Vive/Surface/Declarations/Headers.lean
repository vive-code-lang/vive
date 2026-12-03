-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations

/-! Value declaration headers, through the token immediately before a
    function's implementation. The scoped parser loops expose their
    finite iteration equations for reasoning about the source. -/
namespace Vive.Surface.Parser
open scoped Pass.Recursion

def signedNumber : Parse Int := do
  let neg ← accept "-"
  let n : Int := Int.ofNat (← number (← take))
  return if neg then -n else n

def duplicate (t : Token) (what : String) : Parse α :=
  parseError t "S_DUPLICATE" what

def parseDomain (n : Token) : Parse DeclValue := do
  expect "="; let low ← signedNumber; expect ".."; let high ← signedNumber; expect ";"
  if low > high then parseError n "S_DOMAIN" "domain lower bound exceeds upper bound"
  if (low < 0 && (low < -(2^63) || high >= 2^63)) || high >= 2^64 then
    parseError n "S_UNSUPPORTED" "domain exceeds its signed or unsigned word carrier"
  return .domain low high

/-- A nonempty list. A comma commits the parser to one more item. -/
@[specialize] def commaList (item : Parse α) : Parse (Array α) := do
  let mut xs := #[← item]
  while ← accept "," do xs := xs.push (← item)
  return xs

@[specialize] def parens (item : Parse α) : Parse (Array α) := do
  expect "("
  if ← accept ")" then return #[]
  let xs ← commaList item
  expect ")"
  return xs

def namesInParens := parens identifier

def parseRecord (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "scalar records require monomorphic declarations"
  expect "{"
  let mut fields := #[]
  let mut names : Std.HashSet String := {}
  while !(← accept "}") do
    if (← peek).text == "pub" then parseError (← peek) "S_UNSUPPORTED" "explicit field visibility is outside this record profile"
    let field ← identifier; expect ":"; let ty ← typeRef; expect ";"
    if names.contains field.text then duplicate field s!"duplicate record field {field.text}"
    names := names.insert field.text
    fields := fields.push (field,ty)
  if fields.isEmpty then parseError name "S_UNSUPPORTED" "empty scalar records are outside this slice"
  return .record fields

def parseSum (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "generic sums are outside scalar-0"
  expect "{"
  let mut variants := #[]
  let mut tags : Std.HashSet String := {}
  while (← peek).text != "}" do
    let tag ← identifier
    if tag.text == "_" then syntaxError tag "underscore is reserved for discarded pattern payloads"
    if tags.contains tag.text then duplicate tag "duplicate outcome alternative"
    tags := tags.insert tag.text
    let mut payload := #[]
    if ← accept "(" then
      if (← peek).text == ")" then syntaxError (← peek) "nullary alternatives omit parentheses in declarations"
      payload ← commaList typeRef
      expect ")"
    variants := variants.push (tag,payload)
    unless ← accept "," do break
  expect "}"
  if variants.isEmpty then parseError name "S_UNSUPPORTED" "empty sums are outside scalar-0"
  return .sum variants

def parseEffects : Parse (Option (Array Token)) := do
  unless ← accept "!" do return none
  expect "{"
  let mut effects := #[]
  unless ← accept "}" do
    repeat
      let t ← take
      unless t.text == "spawn" do parseError t "S_EFFECT" s!"unknown effect {t.text}"
      if effects.any (fun (e : Token) => e.text == t.text) then parseError t "S_EFFECT" s!"duplicate effect {t.text}"
      effects := effects.push t
      if ← accept "}" then break
      expect ","
  if (← peek).text == "!" then parseError (← peek) "S_EFFECT" "function signature has more than one effect annotation"
  return some effects

def parseExits : Parse (Array ExitDecl) := do
  unless ← accept "exits" do return #[]
  let mut exits := #[]
  for i in [:2] do
    if i != 0 then expect ","
    let edge ← take
    unless ["ok","err"].contains edge.text && !exits.any (fun (e : ExitDecl) => e.edge.text == edge.text) do
      parseError edge "S_SIGNATURE" "expected one ok and one err exit"
    let live ← if (← peek).text == "(" then namesInParens else pure #[]
    expect "="
    let tag ← identifier
    let payload ← if (← peek).text == "(" then namesInParens else pure #[]
    let available := Std.HashSet.ofList (live.toList.map (·.text))
    let projected := Std.HashSet.ofList (payload.toList.map (·.text))
    unless available.size == live.size && available.size == projected.size && payload.all (fun t => available.contains t.text) do
      parseError edge "S_SIGNATURE" "constructor fields must come from the live outputs of this exit"
    exits := exits.push ⟨edge,live,tag,payload⟩
  return exits

def parseMode : Parse ParamMode := do
  match (← peek).text with
  | "view" => discard take; return .view
  | "edit" => discard take; return .edit
  | "take" => discard take; return .take
  | _ => return .value

def parseParam (isPublic : Bool) : Parse ParamDecl := do
  let mode ← parseMode
  let p ← identifier
  unless ← accept ":" do
    if isPublic then parseError p "S_SIGNATURE" "public parameters require explicit contracts"
    return {name := p, mode}
  let ty ← typeRef
  let origin ← if ← accept "@" then some <$> identifier else pure none
  return ⟨p,mode,some ty,origin⟩

def parseParams (isPublic : Bool) : Parse (Array ParamDecl) := parens (parseParam isPublic)

end Vive.Surface.Parser
