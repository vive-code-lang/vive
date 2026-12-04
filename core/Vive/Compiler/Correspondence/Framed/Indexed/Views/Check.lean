-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Locate
import Vive.Compiler.Correspondence.Framed.Indexed.Subscripts

/-! Certify the source expression and its ordered named path at
    the same key as the actual final read. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core

structure Request extends Subscripts where
  root : Nat
  ty : Ty
  shape : ObjectShape
  target : ObjectShape
  last : Endpoint

def Request.point (r : Request) := key r.first
def Request.parts (r : Request) := keys r.first r.rest key

structure Located (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (r : Request) : Prop
    extends Subscripts.Ordered x p q r.toSubscripts where
  receiver : Capture.operand p.script x.receiver = .ok (.reg r.root)
  row : element q r.root = some r.ty
  layout : ObjectShape.ofType p.graph.records r.ty = .ok r.shape
  leaf : ObjectShape.ofType p.graph.records r.leaf = .ok r.target
  route : Route p q r.stop r.leaf r.target r.last.key r.last.slot r.ty r.shape r.root r.point r.parts
  use : Arrives p q r.stop r.dst r.last r.target

def Query.Valid (x : Query) (p : Frame.Order.Program) (q : CheckedProc) := ∃ r, Located x p q r

def locatePath (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) : Result {r // Located x p q r} := do
  let ⟨args,labels⟩ ← x.positions p q
  match slot : Capture.operand p.script x.receiver with
  | .ok (.reg src) =>
    match row : element q src with
    | none => throw "missing typed view receiver"
    | some ty =>
      match head : ObjectShape.ofType p.graph.records ty, tail_ : ObjectShape.ofType p.graph.records args.leaf with
      | .ok s,.ok t =>
        let endpoint ← locate p q table args.stop args.leaf t ty s src (key args.first) (keys args.first args.rest key)
        let hit ← arrival p q table args.stop args.dst endpoint.val t
        return ⟨⟨args,src,ty,s,t,endpoint.val⟩,labels,slot,row,head,tail_,endpoint.property,hit.down⟩
      | .error e,_ | _,.error e => throw e
  | _ => throw "missing projected input"

def all (p : Frame.Order.Program) (q : CheckedProc) (table : Thunk (Result (Sites p q))) :
    (xs : List Query) → Result (PLift (∀ x ∈ xs, x.Valid p q)) :=
  verifyPaths (Query.Valid · p q) fun x => do
    let r ← locatePath x p q (← table.get)
    return ⟨r.val,r.property⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Views
