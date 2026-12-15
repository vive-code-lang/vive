-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Side
import ViveProofs.Libraries.BTree.Sparse
import ViveProofs.Libraries.IndexedSort.Delegate

namespace ViveProofs.Libraries.BTree.Append.Take

open Vive.Core Reference Library IndexedSort Traversal

def code (advance : String) : List Instr :=
  [.step (.unpack 0 [4,5,6,7,8,9,10]) 1 1,.step (.set 11 (.lit 0)) 2 2,
   .step (.borrow 2 4 ⟨false,[]⟩) 3 3,.step (.call advance [] [2,6,9,11,3] []) 9 10,
   .step (.stake 5 (.reg 3) 1) 5 7,.step (.pack 0 [4,5,6,7,8,9,10]) 6 6,.ret true,
   .step (.pack 0 [4,5,6,7,8,9,10]) 8 8,.ret false,
   .step (.endLoans [2]) 4 4,.step (.endLoans [2]) 7 7]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 10 (Advance.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 3 code 10 (Advance.inspect p)

theorem empty (g : Layout p q) (s : Side v v.n) :
    ∃ cost, Returns p pol cost (Machine.frame q #[some s.image,none]) m false #[some s.image,none] m := by
  have nil_ : s.tape.used = 0 := s.ready.stack.at_floor.mpr rfl
  obtain ⟨_,ran⟩ := Advance.empty (pol:=pol) (m:=m) g.inner (Into.zone v false) s.tape nil_
  apply Produces.returns
  refine Produces.start g.body (n:=12) (s:=Bank.empty.set 0 (some s.image)) ?_ rfl
  refine Records.unpack (g.body.site 0) s.fields rfl ?_
  refine At.write (g.body.site 1) 11 0 rfl ?_
  refine At.borrow (g.body.site 2) v.table rfl ?_
  refine At.call g.target (g.body.site 3) id ran rfl (restore_keep rfl) ?_
  refine At.clear (g.body.site 10) 2 rfl ?_
  refine Records.pack (g.body.site 7) s.fields rfl ?_
  exact At.finish (g.body.site 8) #[some s.image,none] rfl ⟨rfl,rfl,rfl⟩

theorem worker (g : Layout p q) (s : Side v i) (low : i < v.n) :
    ∃ n, ∃ dst : Side v (i+1), Returns p pol n (Machine.frame q #[some s.image,none]) m true
      #[some dst.image,some (v.pair i)] m := by
  obtain ⟨_,t,ran,pos,changed⟩ := Advance.worker (pol:=pol) (m:=m) g.inner (Into.zone v false) s.tape s.ready low
  let dst := s.next low t pos changed
  let u := Sparse.mk (v.n-i) s.cells s.tape.path 0
  have hit : u.holds v i := s.items.live_ ⟨Nat.le_refl i,low⟩
  have proof : ∃ n, Returns p pol n (Machine.frame q #[some s.image,none]) m true
      #[some dst.image,some (v.pair i)] m := by
    apply Produces.returns
    refine Produces.start g.body (n:=12) (s:=Bank.empty.set 0 (some s.image)) ?_ rfl
    refine Records.unpack (g.body.site 0) s.fields rfl ?_
    refine At.write (g.body.site 1) 11 0 rfl ?_
    refine At.borrow (g.body.site 2) v.table rfl ?_
    refine At.call g.target (g.body.site 3) (fun b => ((b.set 6 t.path.slot).set 9 (reg t.used)).set 3 (reg (v.slot i)))
      ran rfl (Resident.restore_three rfl) ?_
    refine At.clear (g.body.site 9) 2 rfl ?_
    refine Sparse.takeItem hit low (g.body.site 4) rfl rfl ?_
    rw [show u.n-1 = v.n-(i+1) from Nat.sub_sub ..]
    refine Records.pack (g.body.site 5) dst.fields rfl ?_
    exact At.finish (g.body.site 6) #[some dst.image,some (v.pair i)] rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨n,done⟩ := proof
  exact ⟨n,dst,done⟩

end ViveProofs.Libraries.BTree.Append.Take
