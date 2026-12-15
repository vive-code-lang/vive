-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Size.Code

namespace ViveProofs.Libraries.BTree.Divide.Size

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {pol : RunPolicy} {t : Target p} {m : Memory} {v : Arena}

theorem kids (g : Layout t) (b : Block v.nodes a (h+1) r)
    (children : ∀ j, j≤r.count → counts p pol t m v (r.child j)) (low : i≤r.count) :
    ∀ s, At p pol t.proc 11 8 m (base v a n r i s) (post v a (n+r.slots.length) m) := by
  have := b.hdr.bound
  have := b.hdr.size
  have := v.words
  have loop : ∀ k j, j≤r.count → r.count≤j+k → ∀ s,
      At p pol t.proc 11 8 m (base v a n r j s) (post v a (n+r.slots.length) m) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro j at_ next frame
      let count := n+r.count+mass r j
      obtain ⟨_,ran⟩ := children j at_ count
      have num : count+(r.child j).slots.length=n+r.count+mass r (j+1) := by unfold count;rw [mass];omega
      rw [num] at ran
      refine Resident.testLE (g.site 8) (i:=j) (j:=r.count) (by omega) (by omega) rfl rfl ?_ (by omega)
      intro _
      refine At.set (g.site 9) j.toUInt64 rfl ?_
      refine At.bin (g.site 10) (add (a+10) j) rfl ?_
      refine v.load (g.site 11) (i:=a+10+j) (by omega) (b.read.child j at_ (by omega)) rfl rfl ?_
      refine At.call t (g.site 12) (·.set 2 (reg (n+r.count+mass r (j+1)))) ran rfl (restore_set rfl) ?_
      refine At.lt (g.site 13) (i:=j) (j:=r.count) (by omega) (by omega) rfl rfl ?_ ?_
      · intro advance
        refine At.bin (g.site 14) (add j 1) rfl ?_
        refine At.jump (g.site 15) ?_
        exact At.rebase (ih (fuel-1) (by omega) (j+1) (by omega) (by omega)) rfl
      intro last
      have eq : j=r.count := by omega
      have finish : n+r.count+mass r (j+1)=n+r.slots.length := by rw [eq,Nat.add_assoc,total]
      rw [finish]
      exact At.finish (g.site 16) (args v a (n+r.slots.length)) rfl ⟨rfl,rfl,rfl⟩
  exact loop (r.count-i) i low (by omega)

end ViveProofs.Libraries.BTree.Divide.Size
