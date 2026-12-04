-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Operands
import Vive.Compiler.Correspondence.Framed.Indexed.Approach

/-! Check the selected adapter at every physical implementation of
    the source call. Its handler has the requested declaration, its
    explicit type arguments and the names used by forwarding. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Core

structure Called (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (w : Plan) (r : Roles) where
  name : String
  types : List Ty
  args : List Nat
  yes : Nat
  no : Nat
  callee : CheckedProc
  selected : ResidentEdit.Selected p.graph callee
  adapter : ProcInstance
  handler : ProcInstance
  call : q.code[pc]? = some (.step (.call name types args []) yes no)
  found : p.graph.findProc? name = some callee
  ordinary : callee.decl.nativeLeaf = none
  supplied : EditCall.supplied (available p.graph q pc) args r.arguments
  child : (selected.kind == .child) = r.child
  target : Selection.instanceOf p.context.named selected.proof.call.name = some handler
  requested : Selection.instanceOf p.context.named callee.decl.name = some adapter
  binding : p.context.linked.selectMethod (.ofCall r.handler.name adapter.types []) = .ok handler
  params : r.handler.types ≠ [] → adapter.types = r.handler.types
  fields : w.written.contains ".." → w.extra.fields = (selected.proof.call.handler.decl.args.drop 1).map (·.name)

private theorem bound {r : Result ProcInstance} (h : r.toOption = some x) : r = .ok x := by
  cases r <;> cases h; rfl

def called (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) (r : Roles) (pc : Nat) :
    Result (PLift (Nonempty (Called p q pc w r))) :=
  match site : q.code[pc]? with
  | some (.step (.call name ts args []) y n) =>
    match found : p.graph.findProc? name with
    | some callee =>
      if h : callee.decl.nativeLeaf.isNone ∧ supplied (available p.graph q pc) args r.arguments then
        match ResidentEdit.selected? p.graph callee with
        | some selected =>
          match requested : Selection.instanceOf p.context.named callee.decl.name,
                target : Selection.instanceOf p.context.named selected.proof.call.name with
          | some adapter, some handler =>
            if roles : (selected.kind == .child) = r.child ∧
                (p.context.linked.selectMethod (.ofCall r.handler.name adapter.types [])).toOption == some handler ∧
                (r.handler.types ≠ [] → adapter.types = r.handler.types) ∧
                (w.written.contains ".." → w.extra.fields = (selected.proof.call.handler.decl.args.drop 1).map (·.name)) then
              .ok ⟨⟨name,ts,args,y,n,callee,selected,adapter,handler,site,found,Option.isNone_iff_eq_none.mp h.1,
                h.2,roles.1,target,requested,bound (eq_of_beq roles.2.1),roles.2.2.1,roles.2.2.2⟩⟩
            else .error s!"different resident handler or state formals at {pc} for '{w.handler}'"
          | _,_ => .error s!"missing selected handler at {pc}"
        | none => .error s!"different resident worker '{name}'"
      else .error s!"different resident edit operands at {pc} for '{w.handler}'"
    | none => .error s!"missing resident adapter '{name}'"
  | _ => .error s!"missing resident invocation at {pc}"

def Valid (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) :=
  ∃ r, Resolved src w p.script q r ∧ ∀ pc, Frame.Order.Reached p q r.key pc →
    Indexed.Approach p q r.key (fun j => Nonempty (Called p q j w r)) pc

def check (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) (sites : Indexed.Sites p q) :
    Result (PLift (Valid src p q w)) := do
  let ⟨r,h⟩ ← roles src w p.script q
  let ok ← sites.each r.key _ (Indexed.approach p q sites r.key _ (called p q w r) q.code.size)
  return ⟨r,h,ok.down⟩

def all (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) (sites : Thunk (Result (Indexed.Sites p q))) :
    (ws : List Plan) → Result (PLift (∀ w ∈ ws, Valid src p q w))
  | [] => .ok ⟨by simp⟩
  | w::ws => do
    let ok ← check src p q w (← sites.get)
    let rest ← all src p q sites ws
    return ⟨List.forall_mem_cons.mpr ⟨ok.down,rest.down⟩⟩

end Vive.Compiler.Correspondence.Framed.EditCall
