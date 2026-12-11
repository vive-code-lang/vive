-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.State
import Vive.Surface.Frame.Range

/-! Align written operands and forwarded names with a declaration.
    The editor and both call readers use the same position and override rules. -/
namespace Vive.Surface.Frame

/-- Align the explicit prefix and suffix with the declaration. Only the
    fields between them need a synthesized operand. -/
def expandRangeM (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (middle : α → List β → Compile (List α)) : Compile (List α) := do
  match alignArguments args fields isRange with
  | .direct => return args
  | .invalid => problem site "expected one forwarded argument range within the declared places"
  | .gap before gap omitted after_ => return before ++ (← middle gap omitted) ++ after_

def expandRange (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (operand : α → β → α) : Compile (List α) :=
  expandRangeM site args fields isRange fun gap omitted => pure (omitted.map (operand gap))

def forwardPlaces (site : Token) (args fields : List α) (spelling : α → String) :=
  expandRange site args fields (fun arg => spelling arg == "..") (fun _ field => field)

def missingForwardedPlace (key : String) := s!"no visible place '{key}' to forward"

private def requireVisible (site : Token) (key : String) : Compile Unit := do
  unless (← get).cursor.hasPlace key do problem site (missingForwardedPlace key)

def requireRole (site : Token) (key : String) (live : Bool) : Compile Unit :=
  if key == anonymousResult then problem site "supply the anonymous result positionally"
  else if live then requireVisible site key else pure ()

/-- Physical forwarding can introduce vacant destinations in a logical fn.
    A live input must be visible even when an internal slot has its name. -/
def forwardActuals (site : Token) (args : List String) (fields : List β)
    (key : β → String) (live : β → Bool) : Compile (List String) :=
  expandRangeM site args fields (· == "..") fun _ omitted => do
    let physical := (← get).logical.isNone
    omitted.mapM fun field => do
      let n := key field
      requireRole site n (physical || live field)
      return n

/-- Only labels immediately following the range can override its positions. -/
def namedRange (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (named : α → Option (Token × α))
    (fill : α → List β → List (Token × α) → Compile (List α)) : Compile (List α) := do
  let mut positional := #[]
  let mut labels := #[]
  let mut afterRange := false
  for arg in args do
    if let some pair := named arg then
      unless afterRange do problem pair.1 "a named operand must immediately follow an argument range"
      labels := labels.push pair
    else
      afterRange := isRange arg
      positional := positional.push arg
  expandRangeM site positional.toList fields isRange fun gap omitted => fill gap omitted labels.toList

/-- Append operands in formal order. A matching override takes the place of
    the default, so its supply action is skipped. -/
@[specialize] def selectOverrides [Monad m] (key : β → String) (supply : β → String → m α)
    (extra : Token → m (Array α)) : List β → List (Token × α) → Array α → m (Array α)
  | [], [], out => pure out
  | [], (label,_)::_, _ => extra label
  | f::fs, labels, out =>
    let k := key f
    let named := match labels with
      | (label,value)::more => if label.text == k then some (value,more) else none
      | [] => none
    if let some (value,more) := named then
      selectOverrides key supply extra fs more (out.push value)
    else do
      let value ← supply f k
      selectOverrides key supply extra fs labels (out.push value)

/-- Without a range, names form a suffix. Each omitted position needs
    a default from the declaration. A physical frame has no defaults. -/
def namedSuffix (kind : String) (fields : List β) (key : β → String) (args : List α)
    (named : α → Option (Token × α)) (default? : String → Option α) : Except String (List α) := do
  let (front, rest) := args.span fun a => (named a).isNone
  let labels ← rest.mapM fun a => do
    let some pair := named a | throw "a positional operand follows a named operand"
    return pair
  let unordered := fun (name : String) => s!"'{name}': supply unique names in declaration order"
  let supply := fun (_ : β) (name : String) => do
    if let some value := default? name then return value
    if labels.any (·.1.text == name) then throw (unordered name)
    throw s!"missing required {kind} '{name}'"
  let extra := fun (label : Token) =>
    if fields.any (fun f => key f == label.text) then .error (unordered label.text)
    else .error s!"unknown {kind} '{label.text}'"
  return (← selectOverrides key supply extra (fields.drop front.length) labels front.toArray).toList

def placeOverrides (omitted : List β) (overrides : List (Token × α))
    (key : β → String) (supply : β → Compile α) : Compile (List α) := do
  let extra := fun (label : Token) =>
    if omitted.any (fun field => key field == label.text) then
      problem label s!"'{label.text}': supply unique names in declaration order"
    else problem label s!"'{label.text}' is outside the forwarded range"
  return (← selectOverrides key (fun f _ => supply f) extra omitted overrides #[]).toList

end Vive.Surface.Frame
