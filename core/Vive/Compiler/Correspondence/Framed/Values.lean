-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallResults

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site Comparison)

def predicate (operator lhs rhs : String) (route : Surface.Frame.Alternatives) (negate := false) : Read Unit := do
  let s ← get
  let p := Surface.Frame.Predicate.mk operator negate lhs rhs s.program.commands.size route
  set {s with program := {s.program with predicates := s.program.predicates.push p}}

private def choose (token : Token) (cmp : Comparison) (a b : String) (dst : Option String)
    (yes no : Nat := 1) : Read String := do
  let out ← result dst
  let (op, x, y) := cmp.operands a b
  let (pass, fail) := if cmp.reversed then (no, yes) else (yes, no)
  predicate token.text a b (.select out yes no)
  effect token.toSite ("select." ++ op) [out, x, y, toString pass, toString fail]
  return out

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

private def application (token : Token) (args : List Input) (dst : Option String) : Read String := do
  let ctx ← read
  let target := resolveTarget ctx token.text
  if ["word", "Word"].contains target then
    let [arg] := args | throw "expected one word conversion input"
    if ← fixed (← typeFor arg.term) then
      let d ← result dst
      effect token.toSite "int.cast" [d, ← arg.eval none] .propagate
      return d
    let d ← arg.eval dst
    if dst.isSome then return d else return ← boolWord token.toSite d
  if intrinsic ctx target then
    let mut remaining := args.countP fun x => mayWrite x.term
    let mut reads := #[]
    for arg in args do
      if mayWrite arg.term then remaining := remaining - 1
      let x ← boolWord arg.term.site (← arg.eval none)
      reads := reads.push (← hold arg.term x (remaining != 0))
    consumes reads.toList
    return ← builtin token.toSite target (reads.toList.map (·.saved)) dst
  let some callee ← callee? token | throw s!"unknown value constructor '{token.text}'"
  match ← callee.bind args (dst.map (fun n => [.place n])) with
  | [out] => return out
  | [] => return ""
  | _ => throw "expected one call result"

/-- Inspect the source operands from left to right. Each checked action
    has a refusal edge to the current handler. The terms of a binary
    operator share the ordinary word semantics and its overflow proof. -/
def value (e : Expr) (dst : Option String := none) : Read String := do
  match e with
  | .propagate _ v => value v dst
  | .name n => put n.toSite dst (← name n.text)
  | .literal site n => put site dst (toString n)
  | .boolean site b =>
    if let some d := dst then
      if (← typeOf d) == some "bool" then
        effect site "bool-set" [d, toString b]
        return d
    put site dst (if b then "1" else "0")
  | .field .. => projection e dst
  | .index (.call t args) site i =>
    let mut given := #[]
    for arg in args do given := given.push (Input.mk arg (fun d => value arg d))
    let [order] := given.toList | throw "expected one packed order"
    let out ← result dst
    let endian ← hold order.term (← boolWord order.term.site (← order.eval none)) (mayWrite i)
    let index ← boolWord i.site (← value i none)
    consumes [endian]
    packed site t.text endian.saved fun base fmt =>
      effect site "bytes.read" [out, base, index, fmt] .propagate
    return out
  | .index base site i => load site base (value i none >>= boolWord i.site) dst
  | .unary token arg =>
    match token.text with
    | "&" => borrow token.toSite arg dst
    | "move" => move token.toSite arg dst
    | "-" => arithmetic token "0" (← boolWord arg.site (← value arg none)) dst
    | "!" =>
      let x ← boolWord arg.site (← value arg none)
      choose {token with text := "=="} ⟨.eq, false, false⟩ x "0" dst 1 0
    | other => throw s!"unsupported unary operator '{other}'"
  | .binary token left right =>
    let a ← boolWord left.site (← value left none)
    let held ← hold left a (mayWrite right)
    let b ← boolWord right.site (← value right none)
    consumes [held]
    if let some cmp := Surface.comparison? token.text then
      return ← choose token cmp held.saved b dst 1 0
    arithmetic token held.saved b dst
  | .call token args =>
    let mut given := #[]
    for arg in args do given := given.push (Input.mk arg (fun d => value arg d))
    application token given.toList dst

  | _ => throw s!"unsupported value at line {e.site.line}"
termination_by sizeOf e

def invocation : Expr → Option (Token × Array Expr)
  | .call t args => some (t, args)
  | .propagate _ e => invocation e
  | _ => none

/-- Evaluate the live inputs before allocating names for new result
    positions in an assignment or forwarded logical return. -/
def applyCall? (e : Expr) (dest : Option (List Destination)) : Read Bool := do
  let some (token, args) := invocation e | return false
  let some callee ← callee? token | return false
  let given := args.toList.map fun e => Input.mk e (fun d => value e d)
  discard <| callee.bind given dest
  return true

def word (e : Expr) := value e >>= boolWord e.site

def pair (left right : Expr) : Read (String × String) := do
  let x ← hold left (← word left) (mayWrite right)
  let y ← word right
  consumes [x]
  return (x.saved, y)

end Vive.Compiler.Correspondence.Framed
