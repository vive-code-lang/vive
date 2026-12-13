-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Joins
import Vive.Compiler.Correspondence.Framed.Values

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

private def localWindow (calls : Surface.Frame.Callables) (formal : Source.Formal) :=
  calls.storageType? (formal.type.getD "") matches some (.slice _) | some (.view ..)

/-- A byte member opens a full descriptor before the cut. An inline
    array lends storage through an element grant even to a byte formal. -/
private def grantedParent? (site : Surface.Site) (arg : Surface.Frame.CallOperand) : Read (Option Expr) := do
  let root ← match arg with
    | .place n | .window n .. => pure n
    | .resident .. => return none
  if root.contains '.' then
    let field :: path := (root.splitOn ".").reverse | return none
    let e := Expr.field (.name (site.token (".".intercalate path.reverse))) (site.token field)
    if (← byteProjection? e).isSome then return some e
  if arg matches .window .. then
    let ty := (← nameType root).bind (← read).calls.storageType?
    if ty.any (fun t => t.referent matches .array ..) then return some (.name (site.token root))
  return none

/-- The caller names vacant positions as well as inputs. -/
private def positionalWindow (site : Surface.Site) (op : Operation) (args : List Surface.Frame.CallOperand)
    (edge : Core.Check.Continuation) : Read Bool := do
  let some c ← callee? (site.token op.target) | return false
  let fs := c.signature.frame.formals
  let explicit := (op.policy matches .invoke) ||
    (args.length == fs.length && fs.any (!·.live) && !op.operands.contains "..")
  unless explicit && c.receiver.isNone do return false
  let xs ← liftM (forwarded args (fs.map fun f => .place f.name) Windows.key)
  let calls := (← read).calls
  unless fs.length == xs.length do return false
  let slots ← (fs.zip xs).mapM fun (f,x) => do
    let parent? ← if f.live then grantedParent? site x else pure none
    return (f,x,parent?)
  let separate := !(edge matches .propagate) || !c.signature.retainsOnRefusal
  unless separate || Windows.mayEdit xs || slots.any (fun (f,x,r) => r.isSome || ((x matches .window ..) && localWindow calls f)) do return false
  let mut inputs := #[]
  let mut outputs := #[]
  for (f,x,parent?) in slots do
    if f.live then inputs := inputs.push (c.inputAt site f x parent?)
    else
      let .place key := x | throw "expected a result place"
      outputs := outputs.push (f.name,key)
  issueFrame c site inputs.toList edge outputs.toList
  return true

/-- A clipped slice or typed view gives the worker a locally opened
    descriptor. Its supplied coordinates and grant belong to the
    positional invocation, including when the caller tests its exit. -/
def localWindowCall? (site : Surface.Site) (tokens : Phrase) (op : Operation) (edge : Core.Check.Continuation) : Read Bool := do
  let explicit := (op.policy matches .invoke) && op.selections?.isNone &&
    op.operands.any (fun key => key != ".." && key.contains '.')
  let some written := op.windows? <|> (if explicit then some (op.operands.map .place) else none) | return false
  let scope ← syntaxContext
  unless scope.logical && (op.policy matches .invoke | .infer) do return false
  if ← positionalWindow site op written edge then return true
  unless op.policy matches .infer do return false
  let .ok expr := tokens.read scope Surface.Frame.valueExpression | return false
  let some (token,terms) := invocation expr | return false
  let some callee ← callee? token terms[0]? | return false
  let formals := callee.signature.frame.formals
  let calls := (← read).calls
  unless formals.any (localWindow calls) && formals.all (·.live) do return false
  let inputs ← callee.writtenInputs (terms.toList.map term)
  let expanded := (← liftM (callee.arguments inputs)).actuals
  unless (formals.zip expanded).any (fun (f,x) => x.window?.isSome && localWindow calls f) do return false
  issueFrame callee site inputs edge
  return true

private def receiverBranch? (ctx : SyntaxContext) (tokens : Phrase) (edge : Core.Check.Continuation) : Read Bool := do
  let some (t,args,next) := Surface.Frame.testedMethod? (tokens.cursor ctx) | return false
  unless next.pos == tokens.length do return false
  let some c ← callee? t args[0]? | return false
  if c.receiver.isNone && t.indexedMethod?.isNone then return false
  let (xs,outputs) ← liftM (c.signature.testedInputs args)
  let inputs ← c.writtenInputs (xs.toList.map term)
  let expanded := (← liftM (c.arguments inputs)).actuals
  if ← expanded.anyM residentOperand then
    discard <| c.resident inputs none none (some edge) (some outputs)
  else issueFrame c t.toSite inputs edge outputs
  return true

def condition (tokens : Phrase) (yes no : String) : Read Unit := do
  let ctx ← syntaxContext
  let (test,accepted,refused) := match tokens with
    | mark :: attempt :: op :: tail =>
      if mark.val.text == "!" && attempt.val.text == "try" &&
          Surface.Frame.placeName op.val.text && op.val.text != "in" then
        (attempt :: op :: tail,no,yes)
      else (tokens,yes,no)
    | _ => (tokens,yes,no)
  if let t :: tail := test then
    if t.val.text == "try" then
      if ← receiverBranch? ctx tail (.branch accepted refused) then return
      match ← liftM (Statement.parse ctx tail) with
      | .operation op (.edge .next) =>
        if ← localWindowCall? t.val.toSite tail op (.branch accepted refused) then return
        return ← perform t.val.toSite op (.branch accepted refused)
      | .join left right (.group (.edge .next)) =>
        return ← joined t.val.toSite left right (.group (.edge (.branch accepted refused)))
      | _ => throw "expected a tested operation"
  let e ← liftM (tokens.read ctx Surface.Frame.valueExpression)
  branch e (.result yes no)

private def test (e : Expr) (target : Option String) : Read Unit := do
  if let some no := target then
    if Surface.Frame.compoundGuard e then
      let yes ← label
      branch e (.result yes no)
      return ← mark e.site yes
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
  if (← typeOf x).any (← read).source.environment.shapes.signedInteger then
    let (_,zero,_) ← operands e.site ⟨.eq,false,false⟩ x "0"
    predicate "!=" x "0" (.branch none (some fail))
    return ← effect e.site "eq" [zero,"0"] (.otherwise fail)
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
