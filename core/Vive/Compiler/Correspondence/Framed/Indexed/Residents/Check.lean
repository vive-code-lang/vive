-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Traversal
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Origin
import Vive.Compiler.Correspondence.Framed.Indexed.Subscripts

/-! The loans acquired by a nested read must follow the declared
    selectors from the named receiver through its terminal field. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core

structure Request extends Subscripts where
  src : Nat
  ty : Ty
  copy : Copy

structure Located (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (r : Request) : Prop
    extends Subscripts.Ordered x p q r.toSubscripts where
  receiver : Origin x p q r.first.value.ready r.src
  shape : (FieldLoan.owner (Views.kind q r.src)).2 = r.ty
  route : Route p q r.stop r.leaf r.copy r.ty r.src r.first r.rest
  use : Operations.Enabled p q r.stop (r.copy.op r.dst)

def Query.Valid (x : Query) (p : Frame.Order.Program) (q : CheckedProc) := ∃ r, Located x p q r

def locatePath (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) : Result {r // Located x p q r} := do
  let ⟨args,labels⟩ ← x.positions p q
  let start ← origin x p q table args.first.value.ready
  let ty := (FieldLoan.owner (Views.kind q start.val)).2
  let copy ← traverse p q table args.stop args.leaf ty start.val args.first args.rest
  let hit ← Operations.check p q table args.stop (copy.val.op args.dst)
  return ⟨⟨args,start.val,ty,copy.val⟩,labels,start.property,rfl,copy.property,hit.down⟩

def all (p : Frame.Order.Program) (q : CheckedProc) (table : Thunk (Result (Sites p q))) :
    (xs : List Query) → Result (PLift (∀ x ∈ xs, x.Valid p q)) :=
  verifyPaths (Query.Valid · p q) fun x => do
    let r ← locatePath x p q (← table.get)
    return ⟨r.val,r.property⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
