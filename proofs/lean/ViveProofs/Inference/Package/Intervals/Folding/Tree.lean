-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Atoms

/-! Read a typed tree against a candidate domain. Each literal must
    fit its carrier and each computed or stored value its domain.
    Constant arithmetic uses the primitive signed or unsigned word
    evaluator. A dynamic branch checks every arm. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

mutual
  def term (g : View) (e : Expr) : Condition (Option Int) := do
    match e with
    | .literal _ n => literal g e (Int.ofNat n)
    | .boolean _ b => store g e (some (if b then 1 else 0))
    | .name _ => pure none
    | .unary op a =>
      if op.text == "-" then
        if let .literal _ magnitude := a then
          discard <| store g a (some (Int.ofNat magnitude))
          return ← literal g e (-Int.ofNat magnitude)
      if let some n ← term g a then
        return ← store g e (Constants.unaryValue g.types (g.typeAt a.site.key) op n) true
      return none
    | .binary op a b =>
      let x ← term g a
      let y ← term g b
      if let (some l,some r) := (x,y) then
        let n ← Condition.checked (Constants.binaryValue g.path g.types g.binder (g.typeAt a.site.key) op l r)
        return ← store g e n true
      return none
    | .call _ args =>
      let values ← args.mapM (term g)
      if let some .convert := g.target e.site.key then
        return ← store g e (values[0]?.join) true
      return none
    | .field r key =>
      if let some n := g.types.bound? (g.typeAt r.site.key) key.text then return ← literal g e n
      discard <| term g r
      return none
    | .propagate _ r | .awaitTask _ r => discard <| term g r; return none
    | .index r _ i => discard <| term g r; discard <| term g i; return none
    | .window r _ lo hi => discard <| term g r; discard <| term g lo; discard <| term g hi; return none
    | .matchValue _ x arms =>
      discard <| term g x
      for _has : (_,_,_,arm) in arms do discard <| term g arm
      return none
    | .spawn _ stmts => body g stmts; return none
  termination_by sizeOf e
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have lt := Array.sizeOf_lt_of_mem _has; simp at lt ⊢; omega)

  def body (g : View) (xs : Array Stmt) : Condition Unit := do
    for _has : st in xs do
      match st with
      | .bind _ _ e | .assign _ e | .assignField _ _ e | .capture _ e | .ret _ (some e)
      | .unpack _ _ e | .usingOwner _ _ e => discard <| term g e
      | .branch e yes no => discard <| term g e; body g yes; body g no
      | .loop e sub | .count _ e sub | .patternBind _ _ e sub => discard <| term g e; body g sub
      | .store _ index value => discard <| term g index; discard <| term g value
      | .matchValue _ e arms => discard <| term g e; for _arm : (_,_,sub) in arms do body g sub
      | .taskScope _ sub => body g sub
      | _ => pure ()
  termination_by sizeOf xs
  decreasing_by
    all_goals have outer := Array.sizeOf_lt_of_mem _has
    all_goals simp at outer <;> try omega
    all_goals have inner := Array.sizeOf_lt_of_mem _arm
    all_goals simp at inner
    all_goals omega
end

end ViveProofs.Inference.Package.Intervals.Folding
