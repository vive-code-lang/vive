-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Primitives
import Vive.Compiler.Correspondence.Framed.Values

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

abbrev Route := Surface.Frame.BooleanContext String

/-- The enclosing context determines which operand is needed next. -/
def successors : Route → String × String
  | .result yes no => (yes, no)
  | .negate outer => (successors outer).swap
  | .both rhs outer => (rhs, (successors outer).2)
  | .either rhs outer => ((successors outer).1, rhs)

def branch (e : Expr) (ctx : Route) : Read Unit := do
  let (pass, fail) := successors ctx
  match e with
  | .unary t sub =>
    if t.text == "!" then return ← branch sub (.negate ctx)
  | .binary t left right =>
    if t.text == "&&" || t.text == "||" then
      let second ← label
      branch left (if t.text == "&&" then .both second ctx else .either second ctx)
      mark t.toSite second
      return ← branch right ctx
    if let some cmp := Surface.comparison? t.text then
      let (x, y) ← pair left right
      let (op, a, b) := cmp.operands x y
      predicate t.text x y (.condition ctx)
      let (yes, no) := if cmp.reversed then (fail, pass) else (pass, fail)
      return ← effect t.toSite op [a, b] (.branch yes no)
  | _ => pure ()
  let x ← word e
  predicate "!=" x "0" (.condition ctx)
  effect e.site "eq" [x, "0"] (.branch fail pass)

def condition (tokens : Phrase) (yes no : String) : Read Unit := do
  let ctx ← syntaxContext
  if let t :: tail := tokens then
    if t.val.text == "try" then
      let .operation op (.edge .next) ← liftM (Statement.parse ctx tail) | throw "expected a tested operation"
      return ← perform t.val.toSite op (.branch yes no)
  let e ← liftM (tokens.read ctx Surface.expression)
  branch e (.result yes no)

private def test (e : Expr) (fail : String) : Read Unit := do
  let (arg, negated) := match e with
    | .unary t sub => if t.text == "!" then (sub, true) else (e, false)
    | _ => (e, false)
  if let .binary t a b := arg then
    if let some cmp := Surface.comparison? t.text then
      let (left, right) ← pair a b
      let (op, x, y) := cmp.operands left right
      let yes ← label
      predicate t.text left right (.condition (.result yes fail)) negated
      match op, cmp.reversed != negated with
      | "eq", true => effect t.toSite op [x, y] (.branch fail yes)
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
  for e in conditions.dropLast do test e no
  let some last := conditions.getLast? | throw "missing guard predicate"
  match yes with
  | some label => branch last (.result label no)
  | none => test last no

end Vive.Compiler.Correspondence.Framed
