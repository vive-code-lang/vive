-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Range.Code

namespace ViveProofs.Libraries.BinaryHeap.Range

open Vive.Core Reference Library IndexedSort
open Resident (Storage)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

/-- Work backward through the parents. Sifting builds a heap
    from any ready sequence, including an empty range. -/
theorem build (g : Build p q k) (ready : Ready k xs) (len : n+b≤xs.size) :
    Produces p pol (Machine.frame q (args cap xs b n)) m (built k cap xs b n m) := by
  let done (i : Nat) (ys : Storage) := ∀ out, Change k b ys out →
    Construct k.order n i (window ys b) true (window out b) → built k cap xs b n m true (args cap out b n) m
  have fit : n<UInt64.size := by have := ready.width;omega
  have go : ∀ i ys, i≤n → Ready k ys → n+b≤ys.size → done i ys →
      ∀ s, At p pol q 4 1 m (active cap ys b n i s) (built k cap xs b n m) := by
    intro i
    induction i with
    | zero =>
      intro ys _ ok _ end_ s
      refine At.test (g.body.site 1) true rfl ?_
      exact At.finish (g.body.site 5) (args cap ys b n) rfl (end_ ys (.same ok) .done)
    | succ i ih =>
      intro ys low ok length end_ s
      obtain ⟨_,_,_,after,ran,out,rfl,rfl,eq,change,sift⟩ :=
        Sift.worker (pol:=pol) (m:=m) (cap:=cap) (start:=i) g.inner ok length (by omega)
      subst after
      have next := ih out (by omega) change.ready (change.size.symm ▸ length)
        (fun z h tail_ => end_ z (change.trans h) (.step sift tail_))
      refine Resident.testEq (g.body.site 1) (i:=i+1) (j:=0) rfl rfl (by omega) (by decide) (by omega) ?_
      intro _
      refine At.bin (g.body.site 2) (show (i+1).toUInt64-1=i.toUInt64 by simp) rfl ?_
      refine At.call g.target (g.body.site 3) (·.set 0 (some (.buffer cap out))) ran rfl (restore_set rfl)
        (At.jump (g.body.site 4) ?_)
      exact At.rebase next rfl
  refine Produces.start g.body (n:=4) (s:=input cap xs b n Bank.empty) ?_ rfl
  refine At.bin (g.body.site 0) (half fit) rfl ?_
  exact go _ xs (by omega) ready len (fun out change proof => ⟨out,rfl,rfl,rfl,change,proof⟩) Bank.empty

end ViveProofs.Libraries.BinaryHeap.Range
