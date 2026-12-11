-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Bounds
import Vive.Surface.Syntax.Declarations
import Vive.Surface.Syntax.Lists

/-! Value declaration headers, through the token immediately before a
    function's implementation. The scoped parser loops expose their
    finite iteration equations for reasoning about the source. -/
namespace Vive.Surface.Parser
open scoped Pass.Recursion

def wholeInterval? (name next : Token) : Option Core.IntRep :=
  if next.text == "." then none else Intrinsic.integer? name.text

def parseDomain (n : Token) : Parse DeclValue := do
  expect "="
  if let some bounds := wholeInterval? (← peek) (← peekAt 1) then
    discard take
    expect ";"
    return .domain bounds.lower bounds.upper
  let low ← declaredInteger
  let high ← if ← accept ".." then declaredInteger else pure low
  expect ";"
  if low > high then parseError n "S_DOMAIN" "domain lower bound exceeds upper bound"
  if (low < 0 && (low < -(2^63) || high >= 2^63)) || high >= 2^64 then
    parseError n "S_UNSUPPORTED" "domain exceeds its signed or unsigned word carrier"
  return .domain low high

/-- Braces contain alternatives separated by commas or field groups
    terminated by semicolons. Claim every expanded member at its own site. -/
@[specialize] def members (commas : Bool) (item : Parse α)
    (expand : Array α → Array (Token × β)) (message : Token → String) :
    Parse (Array (Token × β)) := do
  expect "{"
  let mut xs := #[]
  while (← peek).text != "}" do
    xs := xs.push (← item)
    if commas then
      unless ← accept "," do break
  expect "}"
  let entries := expand xs
  discard <| claimBy {} entries Prod.fst message
  return entries

/-- Adjacent names share the next contract and retain their individual sites. -/
def adjacentNames (first : Token) : Parse (Array Token) := do
  return #[first] ++ (← manyWhile (fun t => validName t.text) identifier)

def parseField : Parse (Array (Token × TypeRef)) := do
  if (← peek).text == "pub" then parseError (← peek) "S_UNSUPPORTED" "explicit field visibility is outside this record profile"
  let names ← adjacentNames (← identifier)
  expect ":"; let ty ← typeRef; expect ";"
  return names.map fun name => (name,ty)

def parseRecord (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "scalar records require monomorphic declarations"
  let fields ← members false parseField Array.flatten fun f => s!"duplicate record field {f.text}"
  if fields.isEmpty then parseError name "S_UNSUPPORTED" "empty scalar records are outside this slice"
  return .record fields

def parseVariant : Parse (Token × Array TypeRef) := do
  let tag ← identifier
  if tag.text == "_" then syntaxError tag "underscore is reserved for discarded pattern payloads"
  unless ← accept "(" do return (tag,#[])
  if (← peek).text == ")" then syntaxError (← peek) "nullary alternatives omit parentheses in declarations"
  let payload ← commaList typeRef
  expect ")"
  return (tag,payload)

def parseSum (name : Token) : Parse DeclValue := do
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "generic sums are outside scalar-0"
  let variants ← members true parseVariant id fun _ => "duplicate outcome alternative"
  if variants.isEmpty then parseError name "S_UNSUPPORTED" "empty sums are outside scalar-0"
  return .sum variants

def effectName : Parse Token := do
  let t ← take
  if t.text == "spawn" then return t
  unless Identifier.valid t.text do syntaxError t s!"expected an effect name, found '{t.text}'"
  parseError t "S_EFFECT" s!"unknown effect {t.text}"

def effectSet : Parse (Array Token) := do
  expect "{"
  if ← accept "}" then return #[]
  let grant ← effectName
  if ← accept "}" then return #[grant]
  expect ","
  let duplicate ← effectName
  parseError duplicate "S_EFFECT" s!"duplicate effect {duplicate.text}"

def parseEffects : Parse (Option (Array Token)) := do
  unless ← accept "!" do return none
  let effects ← effectSet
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

def parseParamGroup (isPublic : Bool) : Parse (Array ParamDecl) := do
  let mode ← parseMode
  let first ← identifier
  let names ← adjacentNames first
  unless ← accept ":" do
    if isPublic then parseError first "S_SIGNATURE" "public parameters require explicit contracts"
    return names.map fun name => {name, mode}
  let ty ← typeRef
  let origin ← if ← accept "@" then some <$> identifier else pure none
  return names.map fun name => ⟨name,mode,some ty,origin⟩

def parseParams (isPublic : Bool) : Parse (Array ParamDecl) := do
  return (← parens (parseParamGroup isPublic)).flatten

end Vive.Surface.Parser
