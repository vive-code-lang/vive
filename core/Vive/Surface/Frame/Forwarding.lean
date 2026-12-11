-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.State
import Vive.Surface.Frame.Range

/-! Align written operands and forwarded names with a declaration.
    The editor and both call readers use the same position and override rules. -/
namespace Vive.Surface.Frame

/-- Signature splices publish a qualified path for each independent
    slot. Call labels and diagnostics use that path. -/
def inputLabels (target : Option Source.LogicalCall) : Std.HashMap String String :=
  ((target.bind (·.inputPaths?)).getD []).foldl
    (fun names (slot,path) => names.insert slot (".".intercalate path)) {}

def inputLabel (names : Std.HashMap String String) (slot : String) := names.getD slot slot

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

inductive ForwardError where
  | missing
  | ambiguous (selected : String)

/-- Explain a failed lookup with the authored name, even when the
    receiving signature uses an internal slot for that group member. -/
def ForwardError.message (key : String) : ForwardError → String
  | .missing => s!"no visible place '{key}' to forward"
  | .ambiguous selected => s!"ambiguous '{key}' between '{selected}' and local '{key}', supply a named operand"

/-- A result can acquire a fresh name. A live input needs a visible
    place or a default supplied by its declaration. -/
def forwardRole (site : Token) (key : String) (live : Bool)
    (place : String → α) (fallback? : String → Option α) (label : String → String := id) : Compile α :=
  if key == anonymousResult then problem site "supply the anonymous result positionally"
  else do
    if live && !(← get).cursor.hasPlace key then
      (fallback? key).elim (problem site (ForwardError.message (label key) .missing)) pure
    else pure (place key)

/-- Physical forwarding can introduce vacant destinations in a logical fn.
    A live input must be visible even when an internal slot has its name. -/
def forwardActuals (site : Token) (args : List String) (fields : List β)
    (key : β → String) (live : β → Bool) : Compile (List String) :=
  expandRangeM site args fields (· == "..") fun _ omitted => do
    let physical := (← get).logical.isNone
    omitted.mapM fun field =>
      forwardRole site (key field) (physical || live field) id (fun _ => none)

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

def placeOverrides (omitted : List β) (overrides : List (Token × α))
    (key : β → String) (supply : β → Compile α) : Compile (List α) := do
  let extra := fun (label : Token) =>
    if omitted.any (fun field => key field == label.text) then
      problem label s!"'{label.text}': supply unique names in declaration order"
    else problem label s!"'{label.text}' is outside the forwarded range"
  return (← selectOverrides key (fun f _ => supply f) extra omitted overrides #[]).toList

end Vive.Surface.Frame
