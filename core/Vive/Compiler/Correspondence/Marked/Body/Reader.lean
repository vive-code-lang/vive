-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Expression
import Vive.Compiler.Correspondence.Marked.Body.Transfer
import Vive.Compiler.Correspondence.Marked.Body.Loop

/-! Interpret ownership-relevant source effects before lexical lowering.
Branches select their own scopes. Both an explicit error and a propagated
one initiate cleanup after evaluating the operand and its ordered calls. -/

namespace Vive.Compiler.Correspondence.Marked.Body
open Core

private def use (c : Expression.Source) (pol name : Surface.Token) (expr : Surface.Expr) : Action Unit := do
  let some info := c.fn.exprs[expr.site.key]? | missing "unresolved marked expression"
  let .result (.named owner) _ := info.type | missing "requires a marked resource Result"
  let finish ← readResult (finalizer c owner)
  let select ← readResult (policy pol)
  let v ← active c expr.site .acquisition (← eval c expr)
  own name ⟨← word v, finish, select⟩

private def returns (c : Expression.Source) (site : Surface.Site) (out : Datum) : Action Unit := do
  let .result ok payload := out | missing "requires a Result return value"
  let w ← word payload
  if ok then success w else refuse c site .errorReturn w

private theorem listSize (xs : Array Surface.Stmt) : sizeOf xs.toList < sizeOf xs := by cases xs; simp

def block (c : Expression.Source) (stmts : List Surface.Stmt) : Action Unit := do
  let st :: tail := stmts | return
  match st with
  | .ret site (some e) => returns c site (← eval c e)
  | .usingOwner pol name e => use c pol name e
  | .bind n _ e => bindName n (← eval c e)
  | .assign n e => assign n.text (← eval c e)
  | .transfer tok => loopTransfer tok.text
  | .count name endpoint body => counted c name endpoint.site (← eval c endpoint) (block c body.toList)
  | .assignField n name e =>
    let value ← eval c e
    assign n.text (← setField c.types name.text (← lookup n.text) value)
  | .patternBind t ns e failure =>
    unless ← pattern c.types t ns (← eval c e) do inScope <| block c failure.toList
  | .branch expr y n =>
    if ← truth (← eval c expr) then inScope <| block c y.toList
    else inScope <| block c n.toList
  | .matchValue _ e arms =>
    inScope do
      let value ← eval c e
      let mut hit := false
      for arm in arms.toList.attach do
        if ← pattern c.types arm.val.1 arm.val.2.1 value then
          block c arm.val.2.2.toList
          hit := true
          break
      unless hit do missing "missing Result arm"
  | _ => missing s!"unsupported statement on line {st.site.line}"
  if (← current).motion == .ordinary then block c tail
termination_by sizeOf stmts
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | have := listSize failure; omega
    | have := listSize y; omega
    | have := listSize n; omega
    | have := listSize body; omega
    | obtain ⟨⟨x, y, body⟩, mem⟩ := arm
      have := listSize body
      have sm := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
      simp at sm ⊢
      omega

def entry (c : Expression.Source) (params : Array Surface.ParamDecl) : Action Unit := do
  for (param, i) in params.zipIdx do
    let (_, ty) := c.fn.params[i]!
    let value := Atom.input i
    if c.types.isResource ty then
      match param.mode with
      | .view | .edit => grant param.name (param.mode == .view) value
      | .take => takeInput param.name value (← readResult (finalizer c ty.spelling))
      | .value => missing "requires an owner parameter mode"
    else bindName param.name (.atom value)
  -- The invocation owns all taking parameters before any entry guard.
  for (param,i) in params.zipIdx do
    let (_,ty) := c.fn.params[i]!
    unless c.types.isResource ty || ty == .view .bytes do
      checked param.name.toSite (← readResult (domain c.types ty)) (.input i)

structure Procedure where
  ports : Ports
  script : Script

def read (c : Expression.Source) (records : List Record := []) : Result Procedure := do
  let .function fn := c.fn.decl.value | throw "requires a function"
  let .statements stmts := fn.body | throw "requires a statement body"
  let .result good bad := c.fn.result | throw "requires a scalar Result"
  discard <| domain c.types good
  discard <| domain c.types bad
  let n := fn.params.size
  let body := do
    entry c fn.params
    block c stmts.toList
  return ⟨⟨n, n+1⟩, body.run {records} (fun _ _ => .unsupported "body without return")⟩

structure Certificate (c : Expression.Source) (q : CheckedProc) (scope : Scope := none) where
  body : Procedure
  parsed : read c scope.records = .ok body
  checked : Validation q (body.script.protocol body.ports 0) scope

/-- Every covered path checks the caller's prefix and its exit. -/
def certify (c : Expression.Source) (q : CheckedProc) (scope : Scope := none) : Result (Certificate c q scope) := do
  match h : read c scope.records with
  | .error why => throw why
  | .ok body =>
    let valid ← validate q (body.script.protocol body.ports 0) scope
    return ⟨body, h, valid.down⟩

open Reference

theorem Certificate.responds (cert : Certificate c q scope) (count : args.size = q.decl.args.length)
    (ran : History p policy_ oracle q 0 (entrySlots q args) m h trace ok out n k)
    (included : scope.Includes p := by first | exact Or.inl rfl | exact Or.inr rfl) :
    Responds ⟨entrySlots q args, trace⟩ cert.body.script cert.body.ports ok out :=
  Body.responds (cert.checked.allows count ran included)

theorem Certificate.execution (cert : Certificate c q scope) (count : args.size = q.decl.args.length)
    (ran : Provider.Execution p policy_ oracle (Machine.frame q args) [] m h (.returned ok out) n k)
    (included : scope.Includes p := by first | exact Or.inl rfl | exact Or.inr rfl) :
    ∃ trace, History p policy_ oracle q 0 (entrySlots q args) m h trace ok out n k ∧
      Responds ⟨entrySlots q args, trace⟩ cert.body.script cert.body.ports ok out := by
  obtain ⟨trace, seen⟩ := History.ofExecution ran
  exact ⟨trace, seen, cert.responds count seen included⟩

end Vive.Compiler.Correspondence.Marked.Body
