-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.State

namespace Vive.Surface.Frame.Callables

private def choiceArms : Expr → List Expr → List Expr
  | .call {text := "if word", ..} ⟨[_,a,b]⟩, rest => choiceArms a (choiceArms b rest)
  | e, rest => e :: rest

private abbrev Lenders := List ((Site × String) × String)

/-- A nested result retains its lenders. Visit those inputs before
    reserving the slot for the result itself. -/
private partial def loanInputs {m} [Monad m] (calls : Callables)
    (resolve : Expr → m (Option (Callable × List Expr))) (hint : Expr → m String)
    (term : Expr) (acc : Lenders) : m Lenders := do
  let some (c,actuals) ← resolve term | return acc
  let parents := calls.resultLenders c
  let mut grants := acc
  for f in c.inputs, arg in actuals do
    unless parents.contains f.name do continue
    match arg with
    | .unary op src =>
      unless op.text == "&" && ((fieldPath src).1 matches .name .. | .index ..) do continue
      let declared := if c.typeParams.isEmpty then f.type.filter calls.reborrows else none
      let kind ← declared.elim (hint arg) pure
      grants := ((arg.site,f.name),kind) :: grants
    | .propagate .. | .call .. =>
      let kind := unanchored (← hint arg)
      unless calls.reborrows kind do continue
      grants ← loanInputs calls resolve hint arg grants
      grants := ((arg.site,f.name),kind) :: grants
    | _ => pure ()
  return grants

/-- Reserve shared slots for loans that can back the selected result.
    The caller opens them in operand order. A shorter arm lends
    through the remaining slots when they have the result type. -/
def choiceLenders? {m} [Monad m] (calls : Callables) (prior : Option ChoiceLenders)
    (e : Expr) (out ty : String) (resolve : Expr → m (Option (Callable × List Expr)))
    (hint : Expr → m String) (fresh : String → m String) :
    m (Option ChoiceLenders) := do
  if prior.any (·.result == out) then return prior
  let arms ← (choiceArms e []).mapM fun arm => do
    return (arm.site,(← loanInputs calls resolve hint arm []).reverse)
  let row := arms.foldl (fun (best : List _) (_,xs) => if xs.length > best.length then xs else best) []
  if row.isEmpty then return none
  let types := row.map Prod.snd
  let rows := arms.map fun (_,xs) => xs.map Prod.snd ++ List.replicate (types.length - xs.length) ty
  let same := rows.all (· == types)
  unless same || rows.all (fun xs => (xs.zip types).all fun (a,b) => calls.inlineResult a b) do return none
  let slots ← types.mapM fresh
  let inputs := arms.flatMap fun (_,xs) => (xs.map Prod.fst).zip slots
  let paths := (arms.zip rows).filterMap fun ((site,xs),kinds) =>
    let rest := slots.drop xs.length
    if same && rest.isEmpty then none else
      -- Equal storage can carry different type arguments. Keep each
      -- specialization in the lexical scope of its own call.
      let aliases := if same then [] else slots.zip (kinds.map (TypeNames.storageName calls.parameters))
      some (site,LoanArm.mk (rest.headD out) (rest.zip (rest.drop 1 ++ [out])) aliases)
  return some ⟨out,inputs,paths⟩

end Vive.Surface.Frame.Callables
