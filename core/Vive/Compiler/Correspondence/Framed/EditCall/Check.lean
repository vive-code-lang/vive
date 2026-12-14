-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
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
  handler : Bound toDispatch w .edit selected.proof.call.name selected.proof.call.handler.decl

def called (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) (r : Roles) (homes : Frame.Homes.Reader q) (pc : Nat) :
    Result (PLift (Nonempty (Called p q pc w r))) := do
  let call ← dispatch p q r homes pc
  let some selected := ResidentEdit.selected? p.graph call.callee | throw s!"different resident worker '{call.name}'"
  let h ← call.bind w .edit selected.proof.call.name selected.proof.call.handler.decl
  if kind : (selected.kind == .child) = r.child then return ⟨⟨call,selected,kind,h⟩⟩
  throw s!"different resident kind at {pc} for '{w.handler}'"

def Valid (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) :=
  ∃ r, Resolved src w p.script q r ∧ ∀ pc, Frame.Order.Reached p q r.key pc →
    Indexed.Approach p q r.key (fun j => Nonempty (Called p q j w r)) pc

def check (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) (sites : Indexed.Sites p q) :
    Result (PLift (Valid src p q w)) := do
  let ⟨r,h⟩ ← roles src w p.script q
  let ok ← sites.each r.key _ (Indexed.approach p q sites r.key _ (called p q w r sites.pcs.homes) q.code.size)
  return ⟨r,h,ok.down⟩

def all (src : Frame.Source) (sites : Indexed.Sites p q) :
    (ws : List Plan) → Result (PLift (∀ w ∈ ws, Valid src p q w)) :=
  Certification.all fun w => check src p q w sites

end Vive.Compiler.Correspondence.Framed.EditCall
