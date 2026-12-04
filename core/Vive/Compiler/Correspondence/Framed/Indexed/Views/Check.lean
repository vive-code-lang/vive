-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Locate

/-! Certify the source expression and its ordered named path at
    the same key as the actual final read. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core

structure Request where
  first : Index
  rest : List Index
  root : Nat
  dst : Nat
  ty : Ty
  shape : ObjectShape
  leaf : Ty
  target : ObjectShape
  stop : Nat
  last : Endpoint

def Request.point (r : Request) := key r.first
def Request.parts (r : Request) := keys r.first r.rest key
def Request.indices (r : Request) := r.first :: r.rest
def Request.phases (r : Request) : Frame.Order.Phases := ⟨r.indices.map Index.phase,r.stop⟩

structure Located (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (r : Request) : Prop where
  indices : r.indices.map Index.syntax = x.selectors
  coords : ∀ i ∈ r.indices, i.coordinate.Known p.script i.value
  order : r.phases.Valid p
  receiver : Capture.operand p.script x.receiver = .ok (.reg r.root)
  output : Capture.operand p.script x.output = .ok (.reg r.dst)
  location : Capture.lookup p.script x.ready = .ok r.stop
  row : element q r.root = some r.ty
  value : kind q r.dst = r.leaf
  layout : ObjectShape.ofType p.graph.records r.ty = .ok r.shape
  leaf : ObjectShape.ofType p.graph.records r.leaf = .ok r.target
  route : Route p q r.stop r.leaf r.target r.last.key r.last.slot r.ty r.shape r.root r.point r.parts
  use : Arrives p q r.stop r.dst r.last r.target

def Query.Valid (x : Query) (p : Frame.Order.Program) (q : CheckedProc) := ∃ r, Located x p q r

private def checkAccess (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q)
    (first : Index) (rest : List Index) (origin : (first::rest).map Index.syntax = x.selectors)
    (coords : ∀ i ∈ first::rest, i.coordinate.Known p.script i.value) : Result (PLift (x.Valid p q)) :=
  match a : Capture.operand p.script x.receiver, b : Capture.operand p.script x.output, c : Capture.lookup p.script x.ready with
  | .ok (.reg src),.ok (.reg dst),.ok i =>
    match row : element q src with
    | none => .error "missing typed view receiver"
    | some ty =>
      let leaf := kind q dst
      match head : ObjectShape.ofType p.graph.records ty, tail_ : ObjectShape.ofType p.graph.records leaf with
      | .ok s,.ok t => do
        let endpoint ← locate p q table i leaf t ty s src (key first) (keys first rest key)
        let r := Request.mk first rest src dst ty s leaf t i endpoint.val
        let hit ← arrival p q table i dst endpoint.val t
        if eval_ : r.phases.Valid p then return ⟨r,origin,coords,eval_,a,b,c,row,rfl,head,tail_,endpoint.property,hit.down⟩
        else throw "subscripts may skip or repeat an evaluation position"
      | .error e,_ | _,.error e => .error e
  | _,_,_ => .error "missing projected input, output or endpoint"

private def request (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) : Result (PLift (x.Valid p q)) := do
  let ⟨xs,origin,coords⟩ ← Indexed.resolve p.script x.selectors
  match xs,origin,coords with
  | [],_,_ => throw "missing projected row"
  | first::rest,h,k => checkAccess x p q table first rest h k

def all (p : Frame.Order.Program) (q : CheckedProc) (table : Thunk (Result (Sites p q))) :
    (xs : List Query) → Result (PLift (∀ x ∈ xs, x.Valid p q))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let valid ← (request x p q (← table.get)).mapError fun e => s!"{x.receiver}: {e}"
    let rest ← all p q table xs
    return ⟨List.forall_mem_cons.mpr ⟨valid.down,rest.down⟩⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Views
