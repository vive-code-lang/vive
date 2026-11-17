-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Source.Targets

namespace Vive.Surface.Frame

/-- A range forwards matching place names in declaration order. Explicit
    operands before and after it keep their physical positions. -/
def forwardPlaces (site : Token) (args fields : List α) (spelling : α → String) : Compile (List α) := do
  let (before,rest) := args.span (fun arg => spelling arg != "..")
  if rest.isEmpty then return args
  let after := rest.drop 1
  unless !after.any (fun arg => spelling arg == "..") && before.length + after.length ≤ fields.length do
    problem site "expected one forwarded argument range within the declared places"
  return before ++ (fields.drop before.length).take (fields.length-before.length-after.length) ++ after

/-- An explicit outcome edge or a forwarded place range selects the physical
    calling convention. A range inside a view projection remains an expression. -/
def physicalArguments : Compile Bool := do
  let cursor := (← get).cursor
  let ts := cursor.tokens
  let mut i := cursor.pos + 1
  while ts[i]?.any (fun t => t.text != "(" && t.text != ";" && t.text != "<eof>") do i := i+1
  unless ts[i]?.any (·.text == "(") do return false
  let mut depth := 1
  i := i+1
  while i < ts.size do
    let t := ts[i]!.text
    if t == ".." && depth == 1 && ["(",","].contains ts[i-1]!.text &&
        ts[i+1]?.any (fun n => n.text == ")" || n.text == ",") then return true
    if ["(","["].contains t then depth := depth+1
    if [")","]"].contains t then
      depth := depth-1
      if depth == 0 then return ts[i+1]?.any (fun n => ["else","->","either"].contains n.text)
    if t == ";" || t == "<eof>" then return false
    i := i+1
  return false

def operationHead : Compile (Site × List String) := do
  let start ← peek
  let explicit ← accept "invoke"
  let op ← wordsUntil ["("]
  let invoke := explicit || ((← get).logical.isSome && (← get).calls.contains (Source.Targets.name op))
  let args ← arguments
  let raw ← if invoke && args.contains ".." then do
    let some call ← lookupCall (start.toSite.token op) | problem start s!"unknown signature for {op}"
    let formals := call.frame.formals
    unless call.frame.entry.length == formals.length do problem start "forward named places from an expanded frame"
    forwardPlaces start args (formals.map (·.name)) id
    else if ["pack","unpack"].contains op && (args.contains ".." ||
        (op == "unpack" && (← get).logical.isSome)) then do
      let record :: parts := args | problem start "expected a record place"
      let shapes := (← get).shapes
      let ty ← placeType record
      let fields ← if parts.contains ".." then do
        let some ty := ty | problem start "forwarding requires a typed record place"
        some <$> liftM (shapes.fields ty)
        else pure (ty.bind fun t => (shapes.fields t).toOption)
      if let some fields := fields then
        let names ← forwardPlaces start parts (fields.map (·.1)) id
        if op == "unpack" && (← get).logical.isSome then
          for (n,(_,ty)) in names.zip fields do
            if Identifier.valid n && (← placeType n).isNone then discard <| declare (start.toSite.token n) ty
        pure (record :: names)
      else pure args
    else pure args
  let words := if invoke then "call" :: op :: raw else op :: raw
  let targets := Source.Targets.indices words
  let mut out := #[]
  for (w,i) in words.zipIdx do
    out := out.push (← if i == 0 || targets.contains i then pure w else resolveArgument w)
  return (start.toSite,out.toList)

end Vive.Surface.Frame
