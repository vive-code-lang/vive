-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Allocation.Code
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Resident.Stable (Indices)
open Resident.Stable.Scratch (fresh permits grant deny size_fresh retire)
open Resident.KeySort.Planning (identity)
open Traversal

namespace Allocation

theorem worker (g : Layout p q) (size : n < UInt64.size) :
    ∃ fuel ok mem, Returns p pol fuel (Machine.frame q (args n none)) m ok (args n (value m n ok)) mem ∧
      Receipt pol m n ok mem := by
  let s := base n Bank.empty
  have proof : Produces p pol (Machine.frame q (args n none)) m (answer pol m n) := by
    refine Produces.start g.body (n:=12) (s:=s) ?_ ?_
    · refine At.write (g.body.site 0) 11 n.toUInt64 rfl ?_
      refine At.write (g.body.site 1) 5 0 rfl (At.write (g.body.site 2) 6 0 rfl (At.write (g.body.site 3) 7 0 rfl ?_))
      refine testZero (g.body.site 4) size rfl ?_ ?_
      · intro h; subst n; exact At.rebase (acquire g size (by decide)) rfl
      · intro nz
        obtain ⟨_,words⟩ := Words.worker (p:=p) (pol:=pol) (m:=m) g.counter size 0
        refine At.call g.size (g.body.site 5) (·.set 7 (reg (Words.value n))) words rfl
          (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
        by_cases fit : Words.fits n
        · have eq : Words.value n = Words.words n := by simp [Words.value,Words.words,fit,nz]
          rw [decide_eq_true fit,eq]
          refine At.write (g.body.site 6) 6 20 rfl (At.write (g.body.site 7) 5 40 rfl ?_)
          have done_ := acquire (m:=m) (pol:=pol) g size fit
          simp only [header,active,decide_eq_true nz,root,top,↓reduceIte] at done_
          exact At.rebase done_ rfl
        · rw [decide_eq_false fit]
          exact At.rebase (fail g (.overflow fit)) rfl
    · apply initialSlots (n:=2) (args n none) s rfl _ 10
      intro i b; simp [s,base,Bank.empty,Bank.set,show 0 ≠ i by omega]
  obtain ⟨cost,ok,_,mem,ran,rfl,post⟩ := proof
  exact ⟨cost,ok,mem,ran,post⟩

theorem empty (g : Layout p q) :
    ∃ cost, Returns p pol cost (Machine.frame q (args 0 none)) m true (args 0 (some (image m 0))) (identity (identity m)) := by
  obtain ⟨cost,_,_,ran,ok⟩ := worker (pol:=pol) (m:=m) (n:=0) g (by decide)
  obtain ⟨rfl,rfl⟩ := ok.zero
  exact ⟨cost,ran⟩

theorem Receipt.refusal (h : Receipt pol m n false out) : out.held = m.held := by
  cases h <;> simp [retire,deny,links,nodes,nodeMem,linkMem,Range.next_] <;>
    split <;> simp_all [identity,grant] <;> split <;> simp_all [identity,grant]

end Allocation

end Vacancy

end ViveProofs.Libraries.BTree
