-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Find.Kernel

/-! A search caller reports a position or its presence. The search and
    its caller may use different representations of the same result. -/
namespace Vive.Core.Reference.Library.WordVector.Read
open Adapter Collection.Dense.Edit
open Find (input out)

private abbrev Input (s : Bool) := Sample (fun r : Request => r.vec.found r.key) s
private def values (r : Request) :=
  let pos := r.vec.position r.key
  {Find.slots r pos with units:=pos}
private abbrev env (s : Bool) (x : Input s) := (values x.val).structured

private theorem args (q : Query) (x : Input s) :
    (env s x).slots (input q) = inputs q x.val :=
  Find.arguments q x.val _ _ _

private theorem output (q : Query) (x : Input s) :
    (env s x).slots (out q s) = q.output x.val :=
  Find.answer q x.val x.property _ _

private def find (d : Find.Certificate p proc q) : Summary (env s) p (entry (env s) proc (input q)) m :=
  ⟨true,out q s,m,d.cost,false,fun x => by
    have run := d.finds x.val
    rw [←args q x,←output q x] at run
    exact run,by intro h; contradiction⟩

def cases_ (p : Checked) (q : Query) : Cases q.call Bool Find.Mark (Payload Find.Mark Unit) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify r := r.vec.found r.key
  world := env
  pattern s := ⟨input q,true,out q s,0⟩
  meaning _ x := by
    simp only [Pattern.eval,args,output]
    rfl
  reader s := {
    worker proc slots _ := (queries p proc).findSome? fun g => do
      if h : slots = input g then return h ▸ find (← Find.certify? p proc g)
      none
    primitive := structured? (fun x : Input s => values x.val) }

def certify? (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  (queries p proc).attach.findSome? fun ⟨q,h⟩ =>
    ((cases_ p q).certify? proc).map (Certificate.mk q h)

end Vive.Core.Reference.Library.WordVector.Read
