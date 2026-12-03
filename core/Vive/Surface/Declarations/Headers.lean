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

/-- Each entry reader diagnoses a repeated name at its own source location. -/
@[specialize] def members (commas : Bool) (item : Std.HashSet String → Parse (Token × α)) :
    Parse (Array (Token × α)) := do
  expect "{"
  let mut xs := #[]
  let mut names : Std.HashSet String := {}
  while (← peek).text != "}" do
    let x ← item names
    names := names.insert x.1.text
    xs := xs.push x
    if commas then
      unless ← accept "," do break
  expect "}"
  return xs

def parseField (names : Std.HashSet String) : Parse (Token × TypeRef) := do
  if (← peek).text == "pub" then parseError (← peek) "S_UNSUPPORTED" "explicit field visibility is outside this record profile"
  let field ← identifier; expect ":"; let ty ← typeRef; expect ";"
  if names.contains field.text then duplicate field s!"duplicate record field {field.text}"
  return (field,ty)

def parseRecord (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "scalar records require monomorphic declarations"
  let fields ← members false parseField
  if fields.isEmpty then parseError name "S_UNSUPPORTED" "empty scalar records are outside this slice"
  return .record fields

def parseVariant (tags : Std.HashSet String) : Parse (Token × Array TypeRef) := do
  let tag ← identifier
  if tag.text == "_" then syntaxError tag "underscore is reserved for discarded pattern payloads"
  if tags.contains tag.text then duplicate tag "duplicate outcome alternative"
  unless ← accept "(" do return (tag,#[])
  if (← peek).text == ")" then syntaxError (← peek) "nullary alternatives omit parentheses in declarations"
  let payload ← commaList typeRef
  expect ")"
  return (tag,payload)

def parseSum (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "generic sums are outside scalar-0"
  let variants ← members true parseVariant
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

def optionalNames : Parse (Array Token) := do
  if (← peek).text == "(" then namesInParens else pure #[]

def covers (live payload : Array Token) : Bool :=
  let available := Std.HashSet.ofList (live.toList.map (·.text))
  let projected := Std.HashSet.ofList (payload.toList.map (·.text))
  available.size == live.size && available.size == projected.size && payload.all (fun t => available.contains t.text)

def parseExit (previous : Option Token) : Parse ExitDecl := do
  let edge ← take
  unless ["ok","err"].contains edge.text && !previous.any (·.text == edge.text) do
    parseError edge "S_SIGNATURE" "expected one ok and one err exit"
  let live ← optionalNames
  expect "="
  let tag ← identifier
  let payload ← optionalNames
  unless covers live payload do
    parseError edge "S_SIGNATURE" "constructor fields must come from the live outputs of this exit"
  return ⟨edge,live,tag,payload⟩

def parseExits : Parse (Array ExitDecl) := do
  unless ← accept "exits" do return #[]
  let first ← parseExit none
  expect ","
  let second ← parseExit (some first.edge)
  return #[first,second]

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
