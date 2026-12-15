-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Pop.Choose

namespace ViveProofs.Libraries.BinaryHeap.Pop

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem climb (g : Layout p q key) (a : Ready key xs) (len : n≤xs.size)
    (here : i=0 ∨ i<n) (up : Rising key.order (contents xs) n i)
    (done : ∀ out, Repaired key n xs out → P true (args cap out (some x)) m) :
    Runs p pol q m P 25 (active cap xs x n i) := by
  obtain ⟨_,_,_,mem,ran,out,pos,rfl,rfl,eq,end_⟩ := Rise.worker (pol:=pol) (m:=m) g.rise a cap n len here up
  subst mem
  intro s
  refine At.call g.climb (g.body.site 25) (fun t => (t.set 2 (some (.buffer cap out))).set 4 (reg pos))
    ran rfl (restore_pair rfl) ?_
  refine Records.pack (g.body.site 26) [.buffer cap out] rfl ?_
  exact At.finish (g.body.site 27) (args cap out (some x)) rfl (done out end_)

theorem sink (g : Layout p q key) (a : Ready key xs) (len : n≤xs.size)
    (fix_ : Hole key.order (contents xs) n 0) (done : ∀ out, Repaired key n xs out → P true (args cap out (some x)) m) :
    Runs p pol q m P 12 (active cap xs x n 0) := by
  have go : ∀ fuel i ys, n-i≤fuel → (i=0 ∨ i<n) → Ready key ys → n≤ys.size → Hole key.order (contents ys) n i →
      (∀ out, Repaired key n ys out → P true (args cap out (some x)) m) → Runs p pol q m P 12 (active cap ys x n i) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro i ys left here ready upper hole finish s
      have width := ready.width
      refine divmod (g.body.site 12) (i:=n) (j:=2) (by omega) (by decide) (by decide) rfl rfl ?_
      refine At.lt (g.body.site 13) (i:=i) (j:=n/2) (by omega) (by omega) rfl rfl ?_ ?_
      · intro branch
        refine At.rebase (choose g ready upper branch ?_) rfl
        intro j best t
        have next := best.child.higher
        have inside := best.inside
        have lo : i<ys.size := by omega
        have hi : j<ys.size := by omega
        let z := ys.swap i j
        have edit : Hole key.order (contents z) n j := by
          rw [Resident.Window.contents_swap lo hi];exact hole.descend best
        have more := ih (n-j) (by omega) j z (by omega) (.inr inside) (ready.swap lo hi)
          (by simpa [z] using upper) edit (fun out h => finish out (h.step (by omega) inside upper))
        refine swap (g.body.site 22) ready.width lo hi rfl rfl rfl ?_
        refine At.set (g.body.site 23) j.toUInt64 rfl (At.jump (g.body.site 24) ?_)
        exact At.rebase more rfl
      exact fun end_ => At.rebase (climb g ready upper here (hole.leaf (by omega)) finish) rfl
  exact go n 0 xs (by omega) (.inl rfl) a len fix_ done

end ViveProofs.Libraries.BinaryHeap.Pop
