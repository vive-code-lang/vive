-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.EditCall.Dispatch
import Vive.Compiler.Correspondence.Framed.PairCall.Syntax
import Vive.Compiler.Correspondence.Framed.Indexed.Approach
import Vive.Compiler.Correspondence.SlicePair.Caller
import Vive.Compiler.Correspondence.SlicePair.Arguments

/-! Bind the callback named in each split or ranges request in its
    original module. Resolve both local and imported pair handlers
    before applying the instance's concrete method selection. -/
namespace Vive.Compiler.Correspondence.Framed.PairCall
open Core
open EditCall (Roles)

def Plan.verb (w : Plan) : Source.Targets.HandlerKind :=
  match w.mode with | .split => .split | .ranges => .ranges | .window => .window

def Plan.kind (w : Plan) (r : Roles) : SlicePair.Kind :=
  match w.mode with
  | .split => if r.child then .splitChild else .split
  | .ranges => if r.child then .rangesChild else .ranges
  | .window => if r.child then .windowChild else .window

def target (s : Frame.Source) (w : Plan) : Result ProcInstance := do
  let (name,types) ← s.invocation w.call.target
  let some p := s.slice? | throw "missing pair projection"
  let some target := p.entry? name |
    throw s!"missing original pair handler '{name}'"
  return ⟨target,types⟩

abbrev Resolved (src : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) (r : Roles) :=
  EditCall.Resolved src w.call script q r (target src w)

structure Called (p : Frame.Order.Program) (q : CheckedProc) (pc : Nat) (w : Plan) (r : Roles) extends EditCall.Dispatch p q pc r where
  n : Nat
  header : SlicePair.Header p.graph.records callee.decl (w.kind r) n
  selected : SlicePair.Selected (w.kind r) n p.graph callee
  handler : EditCall.Bound toDispatch w.call w.verb selected.name selected.handler.decl

def called (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) (r : Roles) (homes : Frame.Homes.Reader q) (pc : Nat) :
    Result (PLift (Nonempty (Called p q pc w r))) := do
  let d ← EditCall.dispatch p q r homes pc
  let k := w.kind r
  let n := d.callee.decl.args.length - k.width
  if h : SlicePair.Header p.graph.records d.callee.decl k n then
    let some selected := SlicePair.selected? p.graph d.callee k n | throw s!"different pair adapter '{d.name}'"
    let binding ← d.bind w.call w.verb selected.name selected.handler.decl
    return ⟨d,n,h,selected,binding⟩
  throw s!"different pair signature of '{d.name}'"

def Valid (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) :=
  ∃ r, Resolved src w p.script q r ∧ ∀ pc, Frame.Order.Reached p q r.key pc →
    Indexed.Approach p q r.key (fun j => Nonempty (Called p q j w r)) pc

def check (src : Frame.Source) (p : Frame.Order.Program) (q : CheckedProc) (w : Plan) (sites : Indexed.Sites p q) :
    Result (PLift (Valid src p q w)) := do
  let ⟨r,h⟩ ← EditCall.roles src w.call p.script q (target src w)
  let ok ← sites.each r.key _ (Indexed.approach p q sites r.key _ (called p q w r sites.pcs.homes) q.code.size)
  return ⟨r,h,ok.down⟩

def all (src : Frame.Source) (sites : Indexed.Sites p q) :
    (ws : List Plan) → Result (PLift (∀ w ∈ ws, Valid src p q w)) :=
  Certification.all fun w => check src p q w sites

end Vive.Compiler.Correspondence.Framed.PairCall
