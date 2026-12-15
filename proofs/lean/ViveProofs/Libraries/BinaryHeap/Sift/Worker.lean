-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Sift.Best

namespace ViveProofs.Libraries.BinaryHeap.Sift

open Vive.Core Reference Library IndexedSort
open Resident (Storage)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem worker (g : Layout p q k) (ready : Ready k xs) (len : n+b≤xs.size) (initial : start≤n) :
    Produces p pol (Machine.frame q (args cap xs b start n)) m (result k cap xs b start n m) := by
  let done (a : Storage) (i : Nat) := ∀ z, Change k b a z → IndexedSort.Sift k.order n (window a b) i true (window z b) →
    result k cap xs b start n m true (args cap z b start n) m
  have go : ∀ fuel i a, n-i≤fuel → i≤n → Ready k a → n+b≤a.size → done a i →
      Runs p pol q m (result k cap xs b start n m) 2 (active cap a b start n i) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro i a steps low ok width finish s
      have limit := ok.width
      refine At.lt (g.body.site 2) (i:=i) (j:=n/2) (by omega) (by omega) rfl rfl ?_ ?_
      · intro live
        refine best g ok width live ?_ s
        intro j pick t
        have below := pick.child.higher
        have child := pick.inside
        have here : i+b<a.size := by omega
        have there : j+b<a.size := by omega
        obtain ⟨_,tag,ran,cmp⟩ := Compare.worker (cap:=cap) (m:=m) (pol:=pol) g.inner ok here there
        refine At.bin (g.body.site 15) (offset b i) rfl ?_
        refine At.clear (g.body.site 16) 12 rfl ?_
        refine At.borrow (g.body.site 17) (.buffer cap a) rfl ?_
        refine At.call g.target (g.body.site 18) (·.put 12 tag) ran rfl (restore_set rfl) ?_
        refine At.clear (g.body.site 28) 14 rfl ?_
        refine At.zero (g.body.site 19) tag rfl ?_ ?_
        · intro lower
          let z := a.swap (i+b) (j+b)
          have edit := Change.exchange ok here there
          have next : done z j := by
            intro out changed steps
            rw [window_swap a here there] at steps
            exact finish out (edit.trans changed) (.down pick (cmp.three.lower lower) steps)
          have more := ih (n-j) (by omega) j z (by omega) (by omega) edit.ready (by simpa [z] using width) next
          refine swap (g.body.site 21) ok.width here there rfl rfl rfl ?_
          refine At.set (g.body.site 22) j.toUInt64 rfl (At.jump (g.body.site 23) ?_)
          exact At.rebase more rfl
        intro hi
        have complete := finish a (.same ok) (.done (fun l h lt => k.order.trans (pick.largest l h lt) (cmp.three.right hi)))
        refine At.jump (g.body.site 20) ?_
        exact At.finish (g.body.site 24) (args cap a b start n) rfl complete
      intro leaf
      have stop := finish a (.same ok) (.done (fun _ h _ => by unfold Child at h;omega))
      exact At.finish (g.body.site 24) (args cap a b start n) rfl stop
  have run_ := go n start xs (by omega) initial ready len (fun z used sift => ⟨z,rfl,rfl,rfl,used,sift⟩)
  refine Produces.start g.body (n:=15) (s:=input cap xs b start n Bank.empty) ?_ rfl
  refine At.set (g.body.site 0) start.toUInt64 rfl ?_
  refine At.bin (g.body.site 1) (half (j:=n) (by have := ready.width;omega)) rfl ?_
  exact run_ Bank.empty

end ViveProofs.Libraries.BinaryHeap.Sift
