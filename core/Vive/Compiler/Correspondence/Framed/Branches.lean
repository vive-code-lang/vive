-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Joins
import Vive.Compiler.Correspondence.Framed.Values

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

private def issue (callee : Callee) (site : Surface.Site) (given : List Input) (edge : Core.Check.Continuation)
    (outputs : Bindings := []) : Read Unit := do
  let args ← callee.evaluate given
  let row := args.val.inputs.map fun x => (x.formal,x.bounds?.getD x.actual)
  let frame := CallFrame.mk callee.signature row outputs none
  if !outputs.isEmpty then freshResults callee.signature frame.row
  let outputs ← outputs.mapM fun (key,place) => do return (key,← name place)
  let first ← checkpoint site
  effect site "call" (callee.target.text :: {frame with vacant:=outputs}.row) edge
  let last ← checkpoint site
  let direct := callee.signature.successResults.filterMap fun f =>
    (outputs.lookup f.name).map fun place => Issue.send ⟨f.name,place,place⟩
  let results := CallOutputs.mk direct last last
  let plan := InvocationPlan.mk callee.written (callee.symbol (← read)) callee.signature.frame args.val results none first last
  modify fun s => {s with program := {s.program with calls := s.program.calls.push plan}}

/-- The caller names vacant positions as well as inputs. A subrange of
    a typed slice opens a descriptor before the call, so its proof uses
    the typed grant and the named destinations. -/
private def positionalSlice (site : Surface.Site) (op : Operation) (args : List Surface.Frame.CallOperand)
    (edge : Core.Check.Continuation) : Read Bool := do
  let some c ← callee? (site.token op.target) | return false
  let fs := c.signature.frame.formals
  let explicit := (op.policy matches .invoke) ||
    (args.length == fs.length && fs.any (!·.live) && !op.operands.contains "..")
  unless explicit && c.receiver.isNone do return false
  let xs ← liftM (forwarded args (fs.map fun f => .place f.name) Windows.key)
  let calls := (← read).calls
  let slots := fs.zip xs
  let typed := slots.any fun (f,x) =>
    (x matches .window ..) && (calls.storageType? (f.type.getD "") matches some (.slice _))
  unless fs.length == xs.length && typed do return false
  let mut inputs := #[]
  let mut outputs := #[]
  for (f,x) in slots do
    if f.live then inputs := inputs.push (c.inputAt site f x)
    else
      let .place key := x | throw "expected a result place"
      outputs := outputs.push (f.name,key)
  issue c site inputs.toList edge outputs.toList
  return true

/-- A call that names a typed slice gives the worker a locally opened
    descriptor. Its supplied coordinates and grant belong to the
    positional invocation, including when the caller tests its exit. -/
def sliceCall? (site : Surface.Site) (tokens : Phrase) (op : Operation) (edge : Core.Check.Continuation) : Read Bool := do
  let some written := op.windows? | return false
  let scope ← syntaxContext
  unless scope.logical && (op.policy matches .invoke | .infer) do return false
  if ← positionalSlice site op written edge then return true
  unless op.policy matches .infer do return false
  let .ok expr := tokens.read scope Surface.Frame.valueExpression | return false
  let some (token,terms) := invocation expr | return false
  let some callee ← callee? token terms[0]? | return false
  let formals := callee.signature.frame.formals
  let calls := (← read).calls
  let typed := formals.any (fun f => (calls.storageType? (f.type.getD "")) matches some (.slice _))
  unless typed && formals.all (·.live) do return false
  issue callee site (← callee.writtenInputs (terms.toList.map term)) edge
  return true

def condition (tokens : Phrase) (yes no : String) : Read Unit := do
  let ctx ← syntaxContext
  let (test,accepted,refused) := match tokens with
    | mark :: attempt :: op :: tail =>
      if mark.val.text == "!" && attempt.val.text == "try" &&
          Identifier.valid op.val.text && op.val.text != "in" then
        (attempt :: op :: tail,no,yes)
      else (tokens,yes,no)
    | _ => (tokens,yes,no)
  if let t :: tail := test then
    if t.val.text == "try" then
      match ← liftM (Statement.parse ctx tail) with
      | .operation op (.edge .next) =>
        if ← sliceCall? t.val.toSite tail op (.branch accepted refused) then return
        return ← perform t.val.toSite op (.branch accepted refused)
      | .join left right (.group (.edge .next)) =>
        return ← joined t.val.toSite left right (.group (.edge (.branch accepted refused)))
      | _ => throw "expected a tested operation"
  let e ← liftM (tokens.read ctx Surface.Frame.valueExpression)
  branch e (.result yes no)

private def test (e : Expr) (target : Option String) : Read Unit := do
  let route := target.elim failure pure
  let (arg, negated) := match e with
    | .unary t sub => if t.text == "!" then (sub, true) else (e, false)
    | _ => (e, false)
  if let .binary t a b := arg then
    if let some cmp := Surface.comparison? t.text then
      let (left, right) ← pair a b true
      let (op, x, y) ← operands t.toSite cmp left right
      let yes ← label
      let reversed := cmp.reversed != negated
      let inlineFailure := target.isNone && reversed && (op == "eq" || op == "str-eq")
      let fail ← if inlineFailure then label else route
      predicate t.text left right (.condition (.result yes fail)) negated
      match op, reversed with
      | "eq", true | "str-eq", true => effect t.toSite op [x, y] (.branch fail yes)
      | "lt", true => effect t.toSite "le" [y, x] (.branch yes fail)
      | "le", true => effect t.toSite "lt" [y, x] (.branch yes fail)
      | _, _ => effect t.toSite op [x, y] (.branch yes fail)
      if inlineFailure then
        mark t.toSite fail
        (← get).scope.rescue.restore t.toSite
      mark t.toSite yes
      return
  let fail ← route
  if !negated || target.isSome then
    if ← literalGuard? arg fail negated then return
  let x ← wordInput e
  predicate ">" x "0" (.branch none (some fail))
  effect e.site "lt" ["0", x] (.otherwise fail)

def guardList (conditions : List Expr) (edge : Suffix) : Read Unit := do
  let target ← match edge with
    | .edge .propagate => if (← get).scope.rescue.target.isSome then some <$> failure else pure none
    | .edge (.otherwise no) | .edge (.branch _ no) => pure (some no)
    | _ => throw "expected guard continuations"
  for e in conditions.dropLast do test e target
  let some last := conditions.getLast? | throw "missing guard predicate"
  match edge with
  | .edge (.branch yes no) => branch last (.result yes no)
  | _ => test last target

end Vive.Compiler.Correspondence.Framed
