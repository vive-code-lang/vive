-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Projection.Open
import ViveProofs.Libraries.BTree.Into.Reuse.Worker
import ViveProofs.Libraries.BTree.Into.Clear
import ViveProofs.Libraries.BTree.Into.ClearReuse
import ViveProofs.Libraries.BTree.Vacancy.Init

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

namespace Recycle

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q Create.setCode 2 (fun f => PLift (Body f Into.Reuse.code 12))
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) :=
  delegate p q 1 Create.setCode 2 (fun f => body? f Into.Reuse.code 12)

def result (v : Arena) (s : Cursor) (x : Interval) :=
  if x.live then #[some (image v s x),none] else #[none,some (wrap (Into.Reuse.image v s))]

theorem worker (g : Layout p q) (fit : Fits v z) (size : Into.Reuse.sized v) (ok : Consuming v s x) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[some (image v s x),none]) m (!decide x.live) (result v s x) m := by
  let a := value v s x
  let b := Into.Reuse.image v s
  obtain ⟨_,ran⟩ := Into.Reuse.worker (m:=m) (pol:=pol) (p:=p) g.inner.down fit size ok
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=4) (s:=Bank.empty.set 0 (some (wrap a))) ?_ rfl
  refine Records.unpack (g.body.site 0) [a] rfl ?_
  by_cases live : x.live
  · simp only [Into.Reuse.result,result,live,decide_true,↓reduceIte,Bool.not_true] at ran ⊢
    refine At.call g.target (g.body.site 1) id ran rfl (by exact Nat.le_refl 2) (restore_keep rfl) ?_
    refine Records.pack (g.body.site 4) [a] rfl ?_
    exact At.finish (g.body.site 5) #[some (wrap a),none] rfl ⟨rfl,rfl,rfl⟩
  · simp only [Into.Reuse.result,result,live,decide_false,↓reduceIte,Bool.not_false] at ran ⊢
    refine At.call g.target (g.body.site 1) (fun u => (u.set 3 none).set 2 (some b)) ran rfl
      (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
    refine Records.pack (g.body.site 2) [b] rfl ?_
    exact At.finish (g.body.site 3) #[none,some (wrap b)] rfl ⟨rfl,rfl,rfl⟩

end Recycle

namespace CreateSet

def code (name : String) : List Instr :=
  [.step (.call name [] [2, 1] []) 1 3,
   .step (.pack 0 [2]) 2 2,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (Vacancy.Init.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 0 code 1 (Vacancy.Init.inspect p)

open Vacancy.Init (args capacity)
open Vacancy.Allocation (Receipt)

theorem worker (g : Layout p q) (size : n < UInt64.size) :
    ∃ cost ok mem, Returns p pol cost (Machine.frame q (args n none)) m ok
      (args n ((Vacancy.Allocation.value m (capacity n) ok).map wrap)) mem ∧ Receipt pol m (capacity n) ok mem := by
  let val := Vacancy.Allocation.image m (capacity n)
  obtain ⟨_,ok,mem,ran,state⟩ := Vacancy.Init.worker (m:=m) (pol:=pol) g.inner size
  have resume : ∃ cost, Returns p pol cost (Machine.frame q (args n none)) m ok
      (args n ((Vacancy.Allocation.value m (capacity n) ok).map wrap)) mem := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=3) (s:=Bank.empty.set 1 (reg n)) ?_ rfl
    refine At.call g.target (g.body.site 0) (·.set 2 (Vacancy.Allocation.value m (capacity n) ok))
      ran rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    cases ok
    · exact At.finish (g.body.site 3) (args n none) rfl ⟨rfl,rfl,rfl⟩
    · refine Records.pack (g.body.site 1) [val] rfl ?_
      exact At.finish (g.body.site 2) (args n (some (wrap val))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done_⟩ := resume
  exact ⟨cost,ok,mem,done_,state⟩

end CreateSet

namespace ClearSet

def code (name : String) : List Instr :=
  [.step (.unpack 0 [1]) 1 1,
   .step (.call name [] [1] []) 2 4,
   .step (.pack 0 [1]) 3 3,
   .ret true,
   .step (.pack 0 [1]) 5 5,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (Clear.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 1 code 1 (Clear.inspect p)

abbrev Reusable (p : Checked) (q : CheckedProc) := Delegate p q code 1 (ClearReuse.Layout p)
def reusable (p : Checked) (q : CheckedProc) : Option (Reusable p q) := delegate p q 1 code 1 (ClearReuse.inspect p)

private theorem around {f : CheckedProc → Type} (g : Delegate p q code 1 f)
    (run_ : Returns p pol k (Machine.frame g.target.proc #[some a]) m true #[some b] mem) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (wrap a)]) m true #[some (wrap b)] mem := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some (wrap a))) ?_ rfl
  refine Records.unpack (g.body.site 0) [a] rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 1 (some b)) run_ rfl (by exact Nat.le_refl 1) (restore_set (by simp) rfl) ?_
  refine Records.pack (g.body.site 2) [b] rfl ?_
  exact At.finish (g.body.site 3) #[some (wrap b)] rfl ⟨rfl,rfl,rfl⟩

theorem clear (g : Layout p q) (fit : Fits v z) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some (wrap v.object)]) m true
      #[some (wrap (Vacancy.Allocation.image m 0))] (Clear.finish v m) := by
  obtain ⟨_,ran⟩ := Clear.worker (m:=m) (pol:=pol) g.inner fit
  exact around g ran

theorem reuse (g : Reusable p q) (fit : Fits v z) (size : Into.Reuse.sized v) :
    ∃ cost out, Returns p pol cost (Machine.frame q #[some (wrap v.object)]) m true
      #[some (wrap (Into.Reuse.image v out))] (ClearReuse.mem v m) ∧ Consuming v out (ClearReuse.end_ v) := by
  obtain ⟨_,out,ran,ok⟩ := ClearReuse.worker (m:=m) (pol:=pol) g.inner fit size
  obtain ⟨fuel,wrapped⟩ := around g ran
  exact ⟨fuel,out,wrapped,ok⟩

end ClearSet

end Projection

end Into

end ViveProofs.Libraries.BTree
