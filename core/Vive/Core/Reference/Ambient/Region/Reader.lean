-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Route

/-!
Check the selected reduction at its computed program counters, including the specific provider declaration and its permission to evaluate inside the region.
-/

namespace Vive.Core.Reference.Ambient.Region

variable [DecidableEq Op] [DecidableEq IEEE.Ambient.Formula.Program]

instance {d : Plan} : Decidable (d.aligned q) := by unfold Plan.aligned; infer_instance
private instance {d : Plan} : Decidable (d.declared op) := by unfold Plan.declared; infer_instance

private structure Site (d : Plan) (p : Checked) (q : CheckedProc) (call : Nat) where
  key : String
  callee : CheckedProc
  op : AmbientOp
  ok : Nat
  no : Nat
  invoke : q.code[call]? = some (.step (.call key [] d.ids []) ok no)
  resolved : Machine.findProc p key = .ok callee
  leaf : callee.decl.nativeLeaf = some (.ambient op)
  meaning : d.declared op

private def site (d : Plan) (p : Checked) (q : CheckedProc) (pc : Nat) : Option (Site d p q pc) :=
  match hit : q.code[pc]? with
  | some (.step (.call name [] ids []) ok no) =>
    if h : ids = d.ids then
      match found : Machine.findProc p name with
      | .ok callee => match leaf : callee.decl.nativeLeaf with
        | some (.ambient op) => if meaning : d.declared op then some ⟨name,callee,op,ok,no,h ▸ hit,found,leaf,meaning⟩ else none
        | _ => none
      | _ => none
    else none
  | _ => none

def serviceCall (d : Plan) (p : Checked) (q : CheckedProc) (i : Nat) : Option {s : ServiceCall d p q // s.call = i} := do
  let t ← site d p q i
  if private_ : d.next ∉ d.kept.map Prod.fst then
    return ⟨⟨i,t.key,t.callee,t.op,t.ok,t.no,t.invoke,t.resolved,t.leaf,t.meaning,private_⟩,rfl⟩
  none

def cycle (d : Plan) (p : Checked) (q : CheckedProc) (head : Nat) : Option {c : Cycle d p q // c.head = head} := do
  if shape : (d.limit,Atom.word d.limit) ∈ d.context ∧ d.next ∉ d.kept.map Prod.fst then
    match test : q.code[head]? with
    | some (.step op yes done) =>
      if h : op = d.test then
        let ⟨call,reads⟩ ← route d q d.request yes d.invariant d.read
        let ⟨s,at_⟩ ← serviceCall d p q call
        let ⟨cont,back⟩ ← route d q (d.invariant .advance) s.cont d.response d.commit
        if again : cont = head then
          return ⟨⟨s,head,yes,done,shape.1,h ▸ test,at_.symm ▸ reads,again ▸ back⟩,rfl⟩
      none
    | _ => none
  else none

def certify (d : Plan) (p : Checked) (q : CheckedProc) : Option (Code d p q) := do
  if shape : d.aligned q then
    let ⟨head,begin_⟩ ← route d q d.invariant 0 d.intro [.seed,.init]
    let ⟨c,entered⟩ ← cycle d p q head
    let ⟨ret,write⟩ ← route d q d.observation c.done d.invariant [.publish]
    match last : q.code[ret]? with
    | some (.ret true) => return ⟨c,ret,shape,entered.symm ▸ begin_,write,last⟩
    | _ => none
  else none

end Vive.Core.Reference.Ambient.Region
