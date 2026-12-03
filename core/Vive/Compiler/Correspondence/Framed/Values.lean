-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Storage
import Vive.Compiler.Correspondence.Framed.Copies
import Vive.Compiler.Correspondence.Framed.Constructors
import Vive.Compiler.Correspondence.Framed.Membership

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site Comparison)

private def intrinsic (ctx : Context) (n : String) :=
  ctx.source.body.logical.isSome && !(ctx.calls.contains n) &&
    (["min", "max", "clz", "ctz", "sext", "sar", "mulhi"].contains n || (Core.IR.LaneOp.parse? n).isSome)

private def builtin (site : Site) (target : String) (args : List String) (dst : Option String) : Read String := do
  let out ← result dst
  match target, args with
  | "min", [x, y] => effect site "select.lt" [out, x, y, x, y]
  | "max", [x, y] => effect site "select.lt" [out, x, y, y, x]
  | _, _ => effect site target (out :: args)
  return out

private def application (token : Token) (args : List Input) (expected dst : Option String) : Read String := do
  if let some out ← copyBytes? token args dst then return out
  let ctx ← read
  let target := resolveTarget ctx token.text
  if (← fixed target) && !ctx.calls.contains target then
    let [arg] := args | throw "expected one integer conversion input"
    let direct := (← fixedDestination? dst) == some target
    let out ← result (if direct then dst else none) target
    if arg.term matches .literal .. | .unary _ (.literal ..) then discard <| arg.eval (some out)
    else effect token.toSite "int.cast" [out, ← arg.word] .propagate
    if direct then return out
    return ← put token.toSite dst out
  if ["word", "Word"].contains target then
    let [arg] := args | throw "expected one word conversion input"
    if ← fixed (← typeFor arg.term) then
      let d ← result dst
      effect token.toSite "int.cast" [d, ← arg.eval none] .propagate
      return d
    let d ← arg.eval dst
    if dst.isSome then return d else return ← boolWord token.toSite d
  if intrinsic ctx target then
    return ← builtin token.toSite target (← inputWords args) dst
  let some callee ← callee? token | construct token.toSite target args expected dst
  match ← callee.bind args (dst.map (fun n => [.place n])) with
  | [out] => return out
  | [] => return ""
  | _ => throw "expected one call result"

private def invokeTerm (e : Expr) (t : Token) (args : List Term) : Term :=
  let inputs := args.map Term.toInput
  if let some (subject, members) := members? t.text inputs then
    decision e (members.decision t.toSite subject)
  else if t.text == "if word" then
    scalar e fun dst => do
      let [test, yes, no] := args | throw "expected a ternary conditional"
      conditional t.toSite test yes.toInput no.toInput dst
  else {scalar e (application t inputs none) with produce? := some (fun expected => application t inputs expected none)}

private def binary (e : Expr) (t : Token) (lhs rhs : Term) : Term :=
  if t.text == "&&" || t.text == "||" then shortCircuit e (t.text == "&&") lhs rhs
  else if let some cmp := Surface.comparison? t.text then
    compareTerms e t cmp lhs.toInput rhs.toInput
  else scalar e fun dst => do
    if (← dst.mapM typeOf).join == some "bool" && t.text == "^" then
      let a ← holdBefore lhs.term (← lhs.eval none) rhs.term
      let b ← rhs.eval none
      consumes [a]
      effect t.toSite "bool-xor" [dst.get!, a.saved, b]
      return dst.get!
    let (x, y) ← lhs.toInput.pair rhs.toInput dst
    calculate t x y dst

private def unary (e : Expr) (t : Token) (x : Term) : Term :=
  if t.text == "!" then negation e x
  else scalar e fun dst => do
    match t.text with
    | "&" => borrow t.toSite x.term dst
    | "move" => move t.toSite x.term dst
    | "-" =>
      if let .name n := x.term then
        if n.isDecimal then return ← decimal n true dst
      if let some number := negative? e then
        if (← fixedDestination? dst).isSome then return ← put t.toSite dst number
      let v ← if decimals x.term then x.toInput.number x.term dst else x.toInput.word
      minus t v dst
    | other => throw s!"unsupported unary operator '{other}'"

private def readPacked (site : Site) (path : String) (args : List Input) (index : Input)
    (dst : Option String) : Read String := do
  let [order] := args | throw "expected one packed order"
  let out ← result dst
  let (endian, i) ← order.pair index
  packed site path endian fun base fmt =>
    effect site "bytes.read" [out, base, i, fmt] .propagate
  return out

/-- Fold the expression syntax to its value and conditional readings.
    Each binary decision selects which continuation can inspect the next
    term. Arithmetic and calls capture inputs in their written order. -/
def term (e : Expr) : Term :=
  match e with
  | .propagate _ arg =>
    let x := term arg
    {scalar e x.eval with produce? := x.produce?}
  | .name n => scalar e fun dst => do
    if n.isDecimal then return ← decimal n false dst
    put n.toSite dst (← name n.text)
  | .literal site n => scalar e fun dst => put site dst (toString n)
  | .boolean site b => scalar e fun dst => assignBool site dst b
  | .field base _ => scalar e (readPlace e (term base).toInput none)
  | .index (.call t args) site i =>
    let given := args.map fun a => (term a).toInput
    scalar e (readPacked site t.text given.toList (term i).toInput)
  | .index base _ i => scalar e (readPlace e (term base).toInput (some (term i).toInput))
  | .unary t arg => unary e t (term arg)
  | .binary t lhs rhs => binary e t (term lhs) (term rhs)
  | .call t args => invokeTerm e t (args.map term).toList
  | _ => scalar e fun _ => throw s!"unsupported value at line {e.site.line}"
termination_by sizeOf e

def value (e : Expr) (dst : Option String := none) := (term e).eval dst

def word (e : Expr) := (term e).toInput.word

def pair (a b : Expr) := (term a).toInput.pair (term b).toInput

def branch (e : Expr) := (term e).branch

def literalGuard? (arg : Expr) (fail : String) (negated : Bool) : Read Bool := do
  let .call token args := arg | return false
  let inputs := args.toList.map fun e => (term e).toInput
  let some (subject, members) := members? token.text inputs | return false
  members.guard? token.toSite subject fail negated

def invocation : Expr → Option (Token × Array Expr)
  | .call t args => some (t, args)
  | .propagate _ e => invocation e
  | _ => none

/-- Evaluate the live inputs before allocating names for new result
    positions in an assignment or forwarded logical return. -/
def applyCall? (e : Expr) (dest : Option (List Destination)) : Read Bool := do
  let some (token, args) := invocation e | return false
  let some callee ← callee? token | return false
  let given := args.toList.map fun e => (term e).toInput
  discard <| callee.bind given dest
  return true

end Vive.Compiler.Correspondence.Framed
