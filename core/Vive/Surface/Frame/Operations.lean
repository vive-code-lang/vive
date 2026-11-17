-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Source.Targets

namespace Vive.Surface.Frame

/-- A range forwards matching place names in declaration order. Explicit
    operands before and after it keep their physical positions. -/
private def forwardPlaces (site : Token) (args fields : List String) : Compile (List String) := do
  let (before,rest) := args.span (· != "..")
  let after := rest.drop 1
  unless !after.contains ".." && before.length + after.length ≤ fields.length do
    problem site "expected one forwarded argument range within the declared places"
  return before ++ (fields.drop before.length).take (fields.length-before.length-after.length) ++ after

def operationHead : Compile (Site × List String) := do
  let start ← peek
  let invoke ← accept "invoke"
  let op ← wordsUntil ["("]
  let args ← arguments
  let raw ← if invoke && args.contains ".." then do
    let some call ← lookupCall (start.toSite.token op) | problem start s!"unknown signature for {op}"
    let formals := call.frame.formals
    unless call.frame.entry.length == formals.length do problem start "forward named places from an expanded frame"
    forwardPlaces start args (formals.map (·.name))
    else if ["pack","unpack"].contains op && args.contains ".." then do
      let record :: parts := args | problem start "expected a record place"
      let some ty ← placeType record | problem start "forwarding requires a typed record place"
      let fields ← liftM <| (← get).shapes.fields ty
      pure (record :: (← forwardPlaces start parts (fields.map (·.1))))
    else pure args
  let words := if invoke then "call" :: op :: raw else op :: raw
  let targets := Source.Targets.indices words
  let mut out := #[]
  for (w,i) in words.zipIdx do
    out := out.push (← if i == 0 || targets.contains i then pure w else resolveArgument w)
  return (start.toSite,out.toList)

end Vive.Surface.Frame
