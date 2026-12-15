-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Range.Code

namespace ViveProofs.Libraries.BinaryHeap.Range

open Vive.Core Reference Library IndexedSort
open Resident (Storage)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

/-- Transfer the maximum to the suffix and restore heap order
    on the shorter prefix. No storage is allocated. -/
theorem drain (g : Drain p q k) (ready : Ready k xs) (len : n+b≤xs.size) :
    Produces p pol (Machine.frame q (args cap xs b n)) m (drained k cap xs b n m) := by
  let done (i : Nat) (ys : Storage) := ∀ out, Change k b ys out →
    Extract k.order i (window ys b) true (window out b) → drained k cap xs b n m true (args cap out b (min i 1)) m
  have go : ∀ i ys, Ready k ys → i+b≤ys.size → done i ys →
      ∀ s, At p pol q 5 1 m (active cap ys b i 0 s) (drained k cap xs b n m) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro ys valid width end_ s
      have fit := valid.width
      refine At.lt (g.body.site 1) (i:=1) (j:=i) (by decide) (by omega) rfl rfl ?_ ?_
      · intro live
        cases i with
        | zero => omega
        | succ j =>
          have left : b<ys.size := by omega
          have right : j+b<ys.size := by omega
          let zs := ys.swap b (j+b)
          have change : Change k b ys zs := by
            simpa only [Nat.zero_add] using Change.exchange (i:=0) valid (by omega) right
          have order : window zs b=IndexedSort.swap (window ys b) 0 j := by
            simpa only [Nat.zero_add] using window_swap (i:=0) ys (by omega) right
          obtain ⟨_,_,_,after,ran,out,rfl,rfl,eq,edit,sift⟩ :=
            Sift.worker (pol:=pol) (m:=m) (cap:=cap) (b:=b) (n:=j) (start:=0)
              g.inner change.ready (by rw [change.size];omega) (by omega)
          subst after
          rw [order] at sift
          have finish : done j out := by
            intro a h tail_
            rw [show min j 1=min (j+1) 1 by omega]
            exact end_ a ((change.trans edit).trans h) (.step sift tail_)
          have next := ih j (by omega) out edit.ready (by rw [edit.size,change.size];omega) finish
          refine At.bin (g.body.site 2) (show (j+1).toUInt64-1=j.toUInt64 by simp) rfl ?_
          refine At.bin (g.body.site 3) (offset b j) rfl ?_
          refine swap (g.body.site 4) valid.width left right rfl rfl rfl ?_
          refine At.call g.target (g.body.site 5) (·.set 0 (some (.buffer cap out))) ran rfl (restore_set rfl)
            (At.jump (g.body.site 6) ?_)
          exact At.rebase next rfl
      intro short
      have finish := end_ ys (.same valid) (.done (by omega))
      rw [Nat.min_eq_left (show i≤1 by omega)] at finish
      exact At.finish (g.body.site 7) (args cap ys b i) rfl finish
  refine Produces.start g.body (n:=5) (s:=input cap xs b n Bank.empty) ?_ rfl
  refine At.write (g.body.site 0) 3 0 rfl ?_
  exact go n xs ready len (fun out change proof => ⟨out,rfl,rfl,rfl,change,proof⟩) Bank.empty

end ViveProofs.Libraries.BinaryHeap.Range
