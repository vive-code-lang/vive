-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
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

def placeOverrides (omitted : List β) (overrides : List (Token × α))
    (key : β → String) (supply : β → Compile α) : Compile (List α) := do
  let extra := fun (label : Token) =>
    if omitted.any (fun field => key field == label.text) then
      problem label s!"'{label.text}': supply unique names in declaration order"
    else problem label s!"'{label.text}' is outside the forwarded range"
  return (← selectOverrides key (fun f _ => supply f) extra omitted overrides #[]).toList

end Vive.Surface.Frame
