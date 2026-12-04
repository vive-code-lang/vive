-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Step

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace BindEnd

abbrev Layout (p : Checked) (q : CheckedProc) (b : Bool) (job : CheckedProc → Type) :=
  Delegate p q (fun name => Range.Reader.code name b) 1 job

def inspect (p : Checked) (q : CheckedProc) (b : Bool) (read_ : ∀ q, Option (job q)) : Option (Layout p q b job) :=
  delegate p q 1 (fun name => Range.Reader.code name b) 1 read_

theorem lift (g : Layout p q b job)
    (run_ : Returns p pol fuel (Machine.frame g.target.proc #[ref v,some s,word (dir b),none]) m ok
      #[ref v,some t,word (dir b),val] m) :
    ∃ cost, Returns p pol cost (Machine.frame q #[ref v,some s,none]) m ok #[ref v,some t,val] m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=4) (s:=(Bank.empty.set 0 (ref v)).set 1 (some s)) ?_ rfl
  refine At.write (g.body.site 0) 3 (dir b) rfl ?_
  refine At.call g.target (g.body.site 1) (fun z => (z.set 1 (some t)).set 2 val) run_ rfl
    (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
  cases ok
  · exact At.finish (g.body.site 3) #[ref v,some t,val] rfl ⟨rfl,rfl,rfl⟩
  · exact At.finish (g.body.site 2) #[ref v,some t,val] rfl ⟨rfl,rfl,rfl⟩

end BindEnd

namespace Reader

abbrev Layout (p : Checked) (q : CheckedProc) (b : Bool) := BindEnd.Layout p q b (Step.Layout p)
def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) := BindEnd.inspect p q b (Step.inspect p)

theorem worker (g : Layout p q b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (Iter.args v x s none)) m (useful x)
      (Iter.args v (x.next b) out (pair v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Step.worker (m:=m) (pol:=pol) g.inner ok b
  obtain ⟨_,ran⟩ := BindEnd.lift g run_
  exact ⟨_,out,ran,rest⟩

end Reader

end Iter

end Shared

end ViveProofs.Libraries.BTree
