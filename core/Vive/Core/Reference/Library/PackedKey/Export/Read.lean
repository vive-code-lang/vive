-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Proof
import Vive.Core.Reference.Library.PackedKey.Export.Store
import Vive.Core.Reference.Library.PackedKey.Export.Compare

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter

private def reader (p : Checked) (s : Phase) : Reader (world s) p where
  compare := compare s
  calculate := calculate s
  primitive op f m := match op with
    | .openWindow ⟨j,v,pos,qty,none⟩ => window s f m j v pos qty
    | .load j d arg => load s f m j d arg
    | .byteStore dst idx val l => store s f m dst idx val l
    | other => structured? (fun (r : Given s) => symbols r.val) other f m

def paths (p : Checked) : Flow.Flexible scheme p where
  all := [.enter false false,.enter false true,.enter true false,.enter true true,.full]++
    (List.finRange 8).map Phase.tail
  covers := by
    intro k;cases k with
    | enter a b=>cases a <;>cases b <;>simp
    | full=>simp
    | tail n=>simp;exact (show ∀ i : Fin 8,i∈List.finRange 8 by decide) n
  reader := reader p
  sound := sound

private theorem initial (x : Request) (h : VacantLocals q 25) :
    scheme.invariant.state (node (first x))=⟨0,entrySlots q x.args,x.mem⟩ := by
  change (site (route (first x))).eval (values (first x))=_
  have op : site (route (first x))=⟨0,row.enter 25,0⟩ := rfl
  rw [op]
  change Flow.Site.mk 0 ((values (first x)).slots (row.enter 25)) (x.after 0)=_
  rw [x.zero,Env.enter _ _ h];rfl

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation Request.spec p q) := do
  if h : VacantLocals q 25 then
    let c ← (paths p).certify? q
    return c.implementation h 2 fun x => by
      refine ⟨node (first x),rfl,rfl,?_,rfl⟩
      rw [initial x h,entry_vacant_locals h]; rfl
  none
end Vive.Core.Reference.Library.PackedKey.Export
