-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Roles
import Vive.Compiler.Correspondence.Framed.CallOperands

/-! A selected storage callback uses the complete ordered operand
    row and the method instance prescribed by its lexical target. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Core Reference CallOperands

def Roles.values (r : Roles) (s : Slots) := (r.arguments.map (operand s)).toArray

structure Dispatch (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (r : Roles) where
  name : String
  types : List Ty
  args : List Nat
  yes : Nat
  no : Nat
  callee : CheckedProc
  adapter : ProcInstance
  call : q.code[pc]? = some (.step (.call name types args []) yes no)
  found : p.graph.findProc? name = some callee
  ordinary : callee.decl.nativeLeaf = none
  supplied : CallOperands.supplied (available p.graph q pc) args r.arguments
  requested : Selection.instanceOf p.context.named callee.decl.name = some adapter
  params : r.handler.types ≠ [] → adapter.types = r.handler.types

def dispatch (p : Frame.Order.Program) (q : CheckedProc) (r : Roles) (pc : Nat) : Result (Dispatch p q pc r) :=
  match site : q.code[pc]? with
  | some (.step (.call name ts args []) y n) =>
    match found : p.graph.findProc? name with
    | some callee =>
      match requested : Selection.instanceOf p.context.named callee.decl.name with
      | some adapter =>
        if h : callee.decl.nativeLeaf.isNone ∧ supplied (available p.graph q pc) args r.arguments ∧
            (r.handler.types ≠ [] → adapter.types = r.handler.types) then
          .ok ⟨name,ts,args,y,n,callee,adapter,site,found,Option.isNone_iff_eq_none.mp h.1,h.2.1,requested,h.2.2⟩
        else .error s!"different storage operands at {pc} for '{r.handler.name}'"
      | none => .error s!"missing storage instance at {pc}"
    | none => .error s!"missing selected adapter '{name}'"
  | _ => .error s!"missing storage invocation at {pc}"

variable {p : Frame.Order.Program} {r : Roles} {pc : Nat} {q : CheckedProc}

structure Bound (c : Dispatch p q pc r) (name : String) where
  handler : ProcInstance
  target : Selection.instanceOf p.context.named name = some handler
  binding : p.context.linked.selectMethod (.ofCall r.handler.name c.adapter.types []) = .ok handler

def Dispatch.bind (c : Dispatch p q pc r) (name : String) : Result (Bound c name) :=
  match h : p.context.linked.selectMethod (.ofCall r.handler.name c.adapter.types []) with
  | .error why => .error why
  | .ok chosen =>
    if same : Selection.instanceOf p.context.named name == some chosen then .ok ⟨chosen,eq_of_beq same,h⟩
    else .error s!"different storage handler '{r.handler.name}' at {pc}"

theorem Dispatch.prepare (c : Dispatch p q pc r) (width : s.size = q.decl.slots.length)
    (path : Frame.Order.Actual p.graph q policy start pc s log) : prepareCall s c.args [] = .ok (some (r.values s,[])) := by
  have eq := values c.supplied (available_holds (path.size.symm.trans width) path)
  change Except.ok (some ((c.args.map _).toArray,[])) = _
  rw [eq]
  rfl

end Vive.Compiler.Correspondence.Framed.EditCall
