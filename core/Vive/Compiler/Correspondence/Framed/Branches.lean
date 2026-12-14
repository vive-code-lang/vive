-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Joins
import Vive.Compiler.Correspondence.Framed.Values

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr)

private def logicalBranch? (ctx : SyntaxContext) (tokens : Phrase) (edge : Core.Check.Continuation) : Read Bool := do
  unless tokens.callOpening do return false
  let .ok (.call t xs) := tokens.read ctx Surface.Frame.valueExpression | return false
  let some c ← callee? t xs[0]? | return false
  let inputs ← c.writtenInputs (xs.toList.map term)
  if ← c.selectsResident inputs then
    discard <| c.resident inputs none none (some edge)
  else issueFrame c t.toSite inputs edge
  return true

def condition (tokens : Phrase) (yes no : String) : Read Unit := do
  let ctx ← syntaxContext
  let (test,accepted,refused) := match tokens with
    | mark :: attempt :: op :: tail =>
      if mark.val.text == "!" && attempt.val.text == "try" &&
          Surface.Frame.testedOperation op.val true then
        (attempt :: op :: tail,no,yes)
      else (tokens,yes,no)
    | _ => (tokens,yes,no)
  if let t :: tail := test then
    if t.val.text == "try" then
      if ← logicalBranch? ctx tail (.branch accepted refused) then return
      match ← liftM (Statement.parse ctx tail) with
      | .operation op (.edge .next) =>
        return ← readOperation t.val.toSite op (.branch accepted refused)
      | .join left right (.group (.edge .next)) =>
        return ← joined t.val.toSite left right (.group (.edge (.branch accepted refused)))
      | _ => throw "expected a tested operation"
  let e ← liftM (tokens.read ctx Surface.Frame.valueExpression)
  if let .boolean site b := e then
    unless b do goto site no
    return
  branch e (.result yes no)

private def test (e : Expr) (target : Option String) : Read Unit := do
  let compound := Surface.Frame.compoundGuard e
  let target ← if target.isSome then pure target else do
    let rescue := (← get).scope.rescue
    if rescue.target.isSome || (compound && !rescue.closing.isEmpty) then some <$> failure else pure none
  let route := target.elim failure pure
  let guarded := fun (site : Surface.Site) (twoEdges : Bool) (test : String → String → Read Unit) => do
    let yes ← label
    let inlineFailure := twoEdges && target.isNone
    let no ← if inlineFailure then label else route
    test yes no
    if inlineFailure then
      mark site no
      decline site
    mark site yes
  if compound then
    return ← guarded e.site true fun yes no => branch e (.result yes no)
  let (arg, negated) := match e with
    | .unary {text := "!", ..} sub => (sub, true)
    | _ => (e, false)
  if let .binary t a b := arg then
    if let some cmp := Surface.comparison? t.text then
      let (left, right) ← pair a b true
      let (op, x, y) ← operands t.toSite cmp left right
      let reversed := cmp.reversed != negated
      let twoEdges := reversed && (op == "eq" || op == "str-eq")
      return ← guarded t.toSite twoEdges fun yes fail => do
        predicate t.text left right (.condition (.result yes fail)) negated
        match op, reversed with
        | "eq", true | "str-eq", true => effect t.toSite op [x, y] (.branch fail yes)
        | "lt", true => effect t.toSite "le" [y, x] (.branch yes fail)
        | "le", true => effect t.toSite "lt" [y, x] (.branch yes fail)
        | _, _ => effect t.toSite op [x, y] (.branch yes fail)
  let fail ← route
  if !negated || target.isSome then
    if ← memberGuard? arg fail negated then return
  let x ← (term e).toInput.conditionInput
  predicate ">" x "0" (.branch none (some fail))
  effect e.site "lt" ["0", x] (.otherwise fail)

def guardList (conditions : List Expr) (edge : Suffix) : Read Unit := do
  let target ← match edge with
    | .edge .propagate => pure none
    | .edge (.otherwise no) | .edge (.branch _ no) => pure (some no)
    | _ => throw "expected guard continuations"
  for e in conditions.dropLast do test e target
  let some last := conditions.getLast? | throw "missing guard predicate"
  match edge with
  | .edge (.branch yes no) => branch last (.result yes no)
  | _ => test last target

end Vive.Compiler.Correspondence.Framed
