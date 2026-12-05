-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Joins
import Vive.Compiler.Correspondence.Framed.Values

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

private def issue (callee : Callee) (site : Surface.Site) (given : List Input) (edge : Core.Check.Continuation) : Read Unit := do
  let args ← callee.evaluate given
  let first ← checkpoint site
  let row := args.val.inputs.map fun x => x.bounds?.getD x.actual
  effect site "call" (callee.target.text :: row) edge
  let last ← checkpoint site
  let results := CallOutputs.mk [] last last
  let plan := InvocationPlan.mk callee.written (callee.symbol (← read)) callee.signature.frame args.val results none first last
  modify fun s => {s with program := {s.program with calls := s.program.calls.push plan}}

/-- A call that names a typed slice gives the worker a locally opened
    descriptor. Its supplied coordinates and grant belong to the
    positional invocation, including when the caller tests its exit. -/
def sliceCall? (site : Surface.Site) (tokens : Phrase) (op : Operation) (edge : Core.Check.Continuation) : Read Bool := do
  if op.windows?.isNone || !(op.policy matches .infer) then return false
  let scope ← syntaxContext
  unless scope.logical do return false
  let .ok expr := tokens.read scope Surface.expression | return false
  let some (token,terms) := invocation expr | return false
  let some callee ← callee? token | return false
  let formals := callee.signature.frame.formals
  let calls := (← read).calls
  let typed := formals.any (fun f => (calls.storageType? (f.type.getD "")) matches some (.slice _))
  unless typed && formals.all (·.live) do return false
  issue callee site (terms.toList.map (fun e => (term e).toInput)) edge
  return true

def condition (tokens : Phrase) (yes no : String) : Read Unit := do
  let ctx ← syntaxContext
  if let t :: tail := tokens then
    if t.val.text == "try" then
      match ← liftM (Statement.parse ctx tail) with
      | .operation op (.edge .next) =>
        if ← sliceCall? t.val.toSite tail op (.branch yes no) then return
        return ← perform t.val.toSite op (.branch yes no)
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
  let x ← wordInput e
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
