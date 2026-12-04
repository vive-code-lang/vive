-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Dispatch
import Vive.Compiler.Correspondence.Framed.Indexed.Approach

/-! Check the selected adapter at every physical implementation of
    the source call. Its handler has the requested declaration, its
    explicit type arguments and the names used by forwarding. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Core

structure Called (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (w : Plan) (r : Roles) extends Dispatch p q pc r where
  selected : ResidentEdit.Selected p.graph callee
  child : (selected.kind == .child) = r.child
  handler : ProcInstance
  target : Selection.instanceOf p.context.named selected.proof.call.name = some handler
  binding : p.context.linked.selectMethod (.ofCall r.handler.name adapter.types []) = .ok handler
  fields : w.written.contains ".." → w.extra.fields = (selected.proof.call.handler.decl.args.drop 1).map (·.name)

def called (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) (r : Roles) (pc : Nat) :
    Result (PLift (Nonempty (Called p q pc w r))) := do
  let call ← dispatch p q r pc
  let some selected := ResidentEdit.selected? p.graph call.callee | throw s!"different resident worker '{call.name}'"
  let h ← call.bind selected.proof.call.name
  if roles : (selected.kind == .child) = r.child ∧
      (w.written.contains ".." → w.extra.fields = (selected.proof.call.handler.decl.args.drop 1).map (·.name)) then
    return ⟨⟨call,selected,roles.1,h.handler,h.target,h.binding,roles.2⟩⟩
  throw s!"different resident handler or state formals at {pc} for '{w.handler}'"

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
