-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Joins
import Vive.Compiler.Correspondence.Framed.Values

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

def condition (tokens : Phrase) (yes no : String) : Read Unit := do
  let ctx ← syntaxContext
  if let t :: tail := tokens then
    if t.val.text == "try" then
      match ← liftM (Statement.parse ctx tail) with
      | .operation op (.edge .next) => return ← perform t.val.toSite op (.branch yes no)
      | .join left right (.group (.edge .next)) =>
        return ← joined t.val.toSite left right (.group (.edge (.branch yes no)))
      | _ => throw "expected a tested operation"
  let e ← liftM (tokens.read ctx Surface.expression)
  branch e (.result yes no)

private def test (e : Expr) (fail : String) (direct : Bool) : Read Unit := do
  let (arg, negated) := match e with
    | .unary t sub => if t.text == "!" then (sub, true) else (e, false)
    | _ => (e, false)
  if !negated || direct then
    if ← literalGuard? arg fail negated then return
  if let .binary t a b := arg then
    if let some cmp := Surface.comparison? t.text then
      let (left, right) ← pair a b
      let (op, x, y) ← operands t.toSite cmp left right
      let yes ← label
      predicate t.text left right (.condition (.result yes fail)) negated
      match op, cmp.reversed != negated with
      | "eq", true | "str-eq", true => effect t.toSite op [x, y] (.branch fail yes)
      | "lt", true => effect t.toSite "le" [y, x] (.branch yes fail)
      | "le", true => effect t.toSite "lt" [y, x] (.branch yes fail)
      | _, _ => effect t.toSite op [x, y] (.branch yes fail)
      mark t.toSite yes
      return
  let x ← word e
  predicate ">" x "0" (.branch none (some fail))
  effect e.site "lt" ["0", x] (.otherwise fail)

def guardList (conditions : List Expr) (edge : Suffix) : Read Unit := do
  let (yes, no) ← match edge with
    | .edge .propagate => do pure (none, ← failure)
    | .edge (.otherwise no) => pure (none, no)
    | .edge (.branch yes no) => pure (some yes, no)
    | _ => throw "expected guard continuations"
  let r := (← get).scope.rescue
  let direct := !(edge matches .edge .propagate) || (r.target.isSome && r.records.isEmpty)
  for e in conditions.dropLast do test e no direct
  let some last := conditions.getLast? | throw "missing guard predicate"
  match yes with
  | some label => branch last (.result label no)
  | none => test last no direct

end Vive.Compiler.Correspondence.Framed
