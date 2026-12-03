-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Operands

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
    let c ← read
    let target := resolveTarget c token.text
    unless intrinsic c target do throw s!"expression call '{token.text}'"
    let mut remaining := args.countP mayWrite
    let mut reads := #[]
    for arg in args do
      if mayWrite arg then remaining := remaining - 1
      let x ← boolWord arg.site (← value arg none)
      reads := reads.push (← hold arg x (remaining != 0))
    consumes reads.toList
    builtin token.toSite target (reads.toList.map (·.saved)) dst
  | _ => throw s!"unsupported value at line {e.site.line}"
termination_by sizeOf e

def word (e : Expr) := value e >>= boolWord e.site

def pair (left right : Expr) : Read (String × String) := do
  let x ← hold left (← word left) (mayWrite right)
  let y ← word right
  consumes [x]
  return (x.saved, y)

end Vive.Compiler.Correspondence.Framed
