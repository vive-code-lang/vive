-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.State

namespace Vive.Surface.Frame.Callables

private def choiceArms : Expr → List Expr → List Expr
  | .call {text := "if word", ..} ⟨[_,a,b]⟩, rest => choiceArms a (choiceArms b rest)
  | e, rest => e :: rest

/-- Plan only the explicit loans that can back the selected result.
    The caller opens them in operand order. A shorter arm can supply
    its result as the lone parent and reborrow it at publication. -/
def choiceLenders? {m} [Monad m] (calls : Callables) (prior : Option ChoiceLenders)
    (e : Expr) (out ty : String) (resolve : Expr → m (Option (Callable × List Expr)))
    (borrow : Token → Expr → m String) (fresh : String → m String) :
    m (Option ChoiceLenders) := do
  if prior.any (·.result == out) then return prior
  let lenders := fun (arm : Expr) => do
    let some (c,actuals) ← resolve arm | return []
    let parents := calls.resultLenders c
    let mut grants := []
    for f in c.inputs, arg in actuals do
      let .unary op src := arg | continue
      unless op.text == "&" && parents.contains f.name do continue
      unless (fieldPath src).1 matches .name .. | .index .. do continue
      let declared := if c.typeParams.isEmpty then f.type.filter calls.reborrows else none
      let kind ← declared.elim (borrow op src) pure
      grants := ((arg.site,some f.name),kind) :: grants
    return grants.reverse
  let arms ← (choiceArms e []).mapM fun arm => do return (arm, ← lenders arm)
  let some (_,row) := arms.find? (fun (_,r) => !r.isEmpty) | return none
  let rows := arms.map fun (arm,xs) => if xs.isEmpty then [((arm.site,none),ty)] else xs
  let types := row.map Prod.snd
  let same := rows.all (fun xs => xs.map Prod.snd == types)
  unless same || rows.all (fun xs => xs.length == types.length &&
    (xs.zip types).all fun ((_,kind),t) => calls.inlineResult kind t) do return none
  let slots ← types.mapM fresh
  -- Equal storage can carry different type arguments. Each call infers
  -- its specialization from the lexical types of its own inputs.
  let aliases := if same then [] else (arms.zip rows).map fun ((arm,_),xs) =>
    (arm.site,slots.zip (xs.map fun (_,t) => TypeNames.storageName calls.parameters t))
  return some ⟨out,rows.flatMap (fun xs => (xs.map Prod.fst).zip slots),aliases⟩

end Vive.Surface.Frame.Callables
