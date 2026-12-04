-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Expression
import Vive.Compiler.Correspondence.Marked.Body.Interface
import Vive.Compiler.Correspondence.Marked.Body.Transfer
import Vive.Compiler.Correspondence.Marked.Body.Repetition
import Vive.Compiler.Correspondence.Marked.Markers

/-! Interpret ownership-relevant source effects before lexical lowering.
Branches select their own scopes. Both an explicit error and a propagated
one initiate cleanup after evaluating the operand and its ordered calls. -/

namespace Vive.Compiler.Correspondence.Marked.Body
open Core

def use (c : Expression.Source) (pol name : Surface.Token) (expr : Surface.Expr) : Action Unit := do
  let some info := c.fn.exprs[expr.site.key]? | missing "unresolved marked expression"
  let .result (.named owner) _ := info.type | missing "requires a marked resource Result"
  let finish ← readResult (finalizer c owner)
  let select ← readResult (policy pol)
  let v ← active c expr.site .acquisition (← eval c expr)
  adoptValue name (.named owner) finish select v


private theorem listSize (xs : Array Surface.Stmt) : sizeOf xs.toList < sizeOf xs := by cases xs; simp

def block (c : Expression.Source) (stmts : List Surface.Stmt) : Action Unit := do
  let st :: tail := stmts | return
  match st with
  | .ret site (some e) => returns c site (← eval c e)
  | .usingOwner pol name e => use c pol name e
  | .bind n _ e | .capture n e => bindName n (← eval c e)
  | .unpack _ ns e => unpackRecord c ns (← eval c e)
  | .assign n e => assign n.text (← eval c e)
  | .transfer tok => loopTransfer tok.text
  | .loop pred body =>
    unless pred matches .boolean _ false do
      let check := condition c pred
      let work := block c body.toList
      if singlePass body then stepWhile check work (missing "unexpected backedge")
      else
        let ports := (← readResult (interface c)).ports
        loopWhile ports pred.site (Surface.Lowering.writes body) (whileBound c pred) check work
  | .count name endpoint body =>
    let v ← eval c endpoint
    let bound ← endpointBound c endpoint.site
    let n ← word v
    let ports := (← readResult (interface c)).ports
    let work := block c body.toList
    let direct := iterations bound 0 n name work
    if singlePass body then direct else loopCount ports name n (Surface.Lowering.writes body) work direct
  | .assignField n name e =>
    let value ← eval c e
    assign n.text (← setField c.types name.text (← lookup n.text) value)
  | .patternBind t ns e failure =>
    unless ← refutable c t ns (← eval c e) do inScope <| block c failure.toList
  | .branch expr y n =>
    if ← condition c expr then inScope <| block c y.toList
    else inScope <| block c n.toList
  | .matchValue _ e arms =>
    inScope do
      let value ← eval c e
      let mut hit := false
      for arm in arms.toList.attach do
        if ← pattern c arm.val.1 arm.val.2.1 value then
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


structure Procedure where
  ports : Ports
  script : Script

private def examine (c : Expression.Source) (records : List Record) (counts : Counts) (capture : Bool) : Result Procedure := do
  let .function fn := c.fn.decl.value | throw "requires a function"
  let .statements stmts := fn.body | throw "requires a statement body"
  let frame ← interface c
  let body := do
    entry c frame
    block c stmts.toList
  return ⟨frame.ports, body.run {records,counts,capture} (fun _ _ => .unsupported "body without return")⟩

def read (c : Expression.Source) (records : List Record := []) (counts : Counts := .expanded) : Result Procedure :=
  examine c records counts false

/-- Each authored request exposes the values retained by its caller. -/
def suspensions (c : Expression.Source) (records : List Record) : Result Procedure :=
  examine c records .expanded true

structure Certificate (c : Expression.Source) (q : CheckedProc) (scope : Scope := none) where
  body : Procedure
  counts : Counts
  parsed : read c scope.records counts = .ok body
  checked : Validation q (body.script.protocol body.ports 0) scope

/-- Every covered path checks the caller's prefix and its exit. -/
def certifyAt (c : Expression.Source) (q : CheckedProc) (scope : Scope) (mode : Counts) :
    Result (Certificate c q scope) := do
  match h : read c scope.records mode with
  | .error why => throw why
  | .ok body =>
    let valid ← validate q (body.script.protocol body.ports 0) scope
    return ⟨body,mode,h,valid.down⟩

def phases (c : Expression.Source) (q : CheckedProc) (scope : Scope) (why : String) :
    Result (Certificate c q scope) :=
  if hasCount c then certifyAt c q scope .phases else .error why

def certify (c : Expression.Source) (q : CheckedProc) (scope : Scope := none) : Result (Certificate c q scope) :=
  match certifyAt c q scope .expanded with
  | .ok cert => .ok cert
  | .error why => phases c q scope why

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
