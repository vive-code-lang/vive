-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree

/-! Align positional operands, forwarded ranges and named overrides. -/
namespace Vive.Surface.Frame

/-- A positional prefix can omit any suffix covered by declared defaults. -/
def defaultSuffix (missing : Nat) (defaults : List α) : List α :=
  let n := defaults.length
  if missing ≤ n then defaults.drop (n - missing) else []

def defaultLiteral (site : Site) (n : Int) :=
  let e := Expr.literal (site.token (toString n.natAbs)) n.natAbs
  if n < 0 then Expr.unary (site.token "-") e else e

inductive ForwardError where
  | missing
  | ambiguous (selected : String)

/-- Explain a failed lookup with the authored name, even when the
    receiving signature uses an internal slot for that group member. -/
def ForwardError.message (key : String) : ForwardError → String
  | .missing => s!"no visible place '{key}' to forward"
  | .ambiguous selected => s!"ambiguous '{key}' between '{selected}' and local '{key}', supply a named operand"

/-- One marker stands for the declared fields between two explicit ends. -/
inductive ArgumentRange (α β : Type) where
  | direct
  | invalid
  | gap (before : List α) (marker : α) (omitted : List β) (after_ : List α)

def alignArguments (args : List α) (fields : List β) (isRange : α → Bool) : ArgumentRange α β :=
  let (before,rest) := args.span (!isRange ·)
  match rest with
  | [] => .direct
  | marker :: after_ =>
    let given := before.length + after_.length
    if !after_.any isRange && given ≤ fields.length then
      .gap before marker ((fields.drop before.length).take (fields.length - given)) after_
    else .invalid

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

/-- Align a positional prefix and ordered labels. The caller supplies
    a default for each position it allows the author to omit. -/
def namedSuffix (kind : String) (fields : List β) (key : β → String) (args : List α)
    (named : α → Option (Token × α)) (default? : β → Option α) : Except String (List α) := do
  let (front, rest) := args.span fun a => (named a).isNone
  let labels ← rest.mapM fun a => do
    let some pair := named a | throw "a positional operand follows a named operand"
    return pair
  let unordered := fun (name : String) => s!"'{name}': supply unique names in declaration order"
  let supply := fun (field : β) (name : String) => do
    if let some value := default? field then return value
    if labels.any (·.1.text == name) then throw (unordered name)
    throw s!"missing required {kind} '{name}'"
  let extra := fun (label : Token) =>
    if fields.any (fun f => key f == label.text) then .error (unordered label.text)
    else .error s!"unknown {kind} '{label.text}'"
  return (← selectOverrides key supply extra (fields.drop front.length) labels front.toArray).toList

end Vive.Surface.Frame
