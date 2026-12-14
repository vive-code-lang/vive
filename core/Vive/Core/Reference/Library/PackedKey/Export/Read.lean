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

private def worker (h : VacantLocals q 25) (c : Flow.Proof scheme.invariant p q) :
    Implementation Request.spec p q where
  cost := ⟨c.rate*2,c.rate⟩
  executes x := by
    have run := c.runs (node (first x))
    unfold Flow.Invariant.run at run
    rw [initial x h] at run
    change x.spec.runs p q (c.rate*2+c.rate*x.groups)
    rw [show c.rate*2+c.rate*x.groups=c.rate*(x.groups+2) by rw [Nat.mul_add,Nat.add_comm]]
    exact run

def certify? (p : Checked) (q : CheckedProc) :=
  if h : VacantLocals q 25 then ((paths p).certify? q).map (worker h) else none
end Vive.Core.Reference.Library.PackedKey.Export
