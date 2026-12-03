-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Access
import ViveProofs.Libraries.Resident.Sort.Kernel
import ViveProofs.Libraries.IndexedSort.Model.Heap

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

variable {w : Window}

namespace Descend

def args (v : Region w) (start n : Nat) (data : Storage) : Slots := w.childArgs data ++ #[reg (v.pos 0),reg start,reg n]

private def entry (v : Region w) (data : Storage) (start n : Nat) (t : Bank) :=
  (((w.child data t).set 4 (reg (v.pos 0))).set 5 (reg start)).set 6 (reg n)

private def state (v : Region w) (data : Storage) (start n i : Nat) (t : Bank) :=
  (((entry v data start n t).set 7 none).set 8 (reg i)).set 9 (reg (n/2))

abbrev result (v : Region w) (start n i : Nat) (data : Storage) (m : Memory) :=
  v.exit m (args v start n) (Sift w.order n (v.read data) i)

variable {v : Region w} (g : Layout p q) (a : Region.Access g.engine v)
  {start n i j : Nat} (valid : v.ready data) (width : n ≤ v.n)

private abbrev PC (g : Layout p q) (pol : RunPolicy) := At p pol g.sift.proc 18

include a valid width in
private theorem parent (best : Best w.order (v.read data) n i j) (t : Bank)
    (descend : ∀ u, v.ready u → ∀ b, PC g pol 5 m (state v u start n j b) (result v start n j u m)) :
    PC g pol 16 m ((state v data start n i t).set 10 (reg j)) (result v start n i data m) := by
  have left := Nat.lt_of_lt_of_le (Nat.lt_trans best.child.higher best.inside) width
  have right := Nat.lt_of_lt_of_le best.inside width
  refine At.compute (g.sift_.site 16) 14 (v.index i) rfl ?_
  refine At.compute (g.sift_.site 17) 12 (v.index j) rfl ?_
  refine a.compare (g.sift_.site 18) valid left right rfl (fun _ => rfl) ?_ ?_
  · intro r cmp
    refine At.zero (g.sift_.site 19) r rfl ?_ ?_
    · intro low
      have cmp := cmp.lower low
      refine At.drop (g.sift_.site 20) r rfl rfl ?_
      refine v.exchange g.engine (g.sift_.site 21) valid left right rfl (fun _ => rfl) ?_
      intro u ready swapped
      refine At.write (g.sift_.site 22) 8 j.toUInt64 rfl (At.jump (g.sift_.site 23) ?_)
      apply At.weaken (At.rebase (descend u ready) rfl)
      rintro ok out mem ⟨outData,mem_,same,live,allow,rest⟩
      rw [swapped] at rest
      exact ⟨outData,mem_,same,live,allow,.down best cmp rest⟩
    · intro high
      have cmp := cmp.right high
      exact At.finish (g.sift_.site 24) (args v start n data) rfl ⟨data,rfl,rfl,valid,by simp,
        .done fun c ch lt => w.order.trans (best.largest c ch lt) cmp⟩
  · intro h
    exact At.finish (g.sift_.site 25) (args v start n data) rfl ⟨data,rfl,rfl,valid,fun _ => h,.refused⟩

include a valid width in
private theorem children (existsLeft : i < n/2) (t : Bank)
    (next : ∀ j, Best w.order (v.read data) n i j → ∀ b,
      PC g pol 16 m ((state v data start n i b).set 10 (reg j)) (result v start n i data m)) :
    PC g pol 6 m (state v data start n i t) (result v start n i data m) := by
  let l := 2*i+1
  let r := 2*i+2
  have left : l < n := by omega
  have sz : n < UInt64.size := Nat.lt_of_le_of_lt width v.sized
  have fits : r < UInt64.size := by omega
  refine At.compute (g.sift_.site 6) 10 (double i) rfl ?_
  refine At.compute (g.sift_.site 7) 10 (inc (2*i)) rfl ?_
  refine At.compute (g.sift_.site 8) 11 (inc l) rfl ?_
  refine At.lt (g.sift_.site 9) fits sz rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.sift_.site 10) 12 (v.index l) rfl ?_
    refine At.compute (g.sift_.site 11) 13 (v.index r) rfl ?_
    refine a.compare (g.sift_.site 12) valid (Nat.lt_of_lt_of_le left width) (Nat.lt_of_lt_of_le inside width)
      rfl (fun _ => rfl) ?_ ?_
    · intro word_ cmp
      refine At.zero (g.sift_.site 13) word_ rfl ?_ ?_
      · intro low
        have cmp := cmp.lower low
        refine At.write (g.sift_.site 14) 10 r.toUInt64 rfl ?_
        refine At.drop (g.sift_.site 15) word_ rfl rfl ?_
        exact At.rebase (next r (Best.right inside cmp)) rfl
      · intro high
        have cmp := cmp.right high
        refine At.drop (g.sift_.site 15) word_ rfl rfl ?_
        exact At.rebase (next l (Best.left left (fun _ => cmp))) rfl
    · intro h
      exact At.finish (g.sift_.site 25) (args v start n data) rfl ⟨data,rfl,rfl,valid,fun _ => h,.refused⟩
  · intro outside
    exact At.rebase (next l (Best.left left (fun h => False.elim (outside h)))) rfl

include a width in
private theorem loop {data : Storage} {i : Nat} (valid : v.ready data) (bound : i < UInt64.size) (t : Bank) :
    PC g pol 5 m (state v data start n i t) (result v start n i data m) := by
  have size : n < UInt64.size := Nat.lt_of_le_of_lt width v.sized
  refine At.lt (g.sift_.site 5) bound (j := n/2) (by omega) rfl rfl ?_ ?_
  · intro active
    refine children g a valid width active t ?_
    intro j best bank
    refine parent g a valid width best bank ?_
    intro u ready b
    exact loop ready (Nat.lt_trans best.inside size) b
  · intro leaf
    refine At.finish (g.sift_.site 24) (args v start n data) rfl ⟨data,rfl,rfl,valid,by simp,.done ?_⟩
    intro c child below
    unfold IndexedSort.Child at child
    omega
termination_by n-i
decreasing_by have := best.child.higher; have := best.inside; omega

include a valid width in
theorem run (bound : i < UInt64.size) :
    Produces p pol (Machine.frame g.sift.proc (args v i n data)) m (result v i n i data m) := by
  refine beginWorker g.sift_ (s := entry v data i n Bank.empty) (n := 18) ?_ (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.write (g.sift_.site 0) 15 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.sift_.site 1) 16 i.toUInt64 rfl ?_
  refine At.write (g.sift_.site 2) 17 n.toUInt64 rfl ?_
  refine At.write (g.sift_.site 3) 8 i.toUInt64 rfl ?_
  refine At.compute (g.sift_.site 4) 9 (half (Nat.lt_of_le_of_lt width v.sized)) rfl ?_
  exact At.rebase (loop g a width valid bound) rfl

end Descend

namespace Fallback

def args (v : Region w) (data : Storage) : Slots := w.childArgs data ++ #[reg (v.pos 0),reg (v.pos v.n)]

private def entry (v : Region w) (data : Storage) (t : Bank) := ((w.child data t).set 4 (reg (v.pos 0))).set 5 (reg (v.pos v.n))

private def fixed (v : Region w) (data : Storage) (t : Bank) :=
  (((entry v data t).set 6 (reg v.n)).put 8 0).set 11 (reg (v.pos 0))

private def building (v : Region w) (data : Storage) (k : Nat) (t : Bank) := (fixed v data t).set 7 (reg k)
private def removing (v : Region w) (data : Storage) (k : Nat) (t : Bank) := (fixed v data t).set 9 (reg k)

private abbrev PC (g : Layout p q) (pol : RunPolicy) := At p pol g.heap.proc 13

variable {v : Region w} (g : Layout p q) (a : Region.Access g.engine v)

include a in
private theorem extract {data : Storage} {k : Nat} (ready : v.ready data) (bound : k ≤ v.n) (b : Bank) :
    PC g pol 10 m (removing v data k b) (v.exit m (args v) (Extract w.order k (v.read data))) := by
  have fits := Nat.lt_of_le_of_lt bound v.sized
  refine At.lt (g.heap_.site 10) (i := 1) (by decide) fits rfl rfl ?_ ?_
  · intro high
    cases k with
    | zero => omega
    | succ j =>
      refine At.compute (g.heap_.site 11) 9 (dec j) rfl ?_
      refine At.compute (g.heap_.site 12) 10 (v.index j) rfl ?_
      refine v.exchange g.engine (g.heap_.site 13) ready (i := 0) (j := j) (by omega) (by omega) rfl (fun _ => rfl) ?_
      intro u ok swap_
      refine resumeData (w := w) g.sift (g.heap_.site 14) (Descend.run g a ok (n := j) (i := 0) (by omega) (by decide)) rfl (fun _ => rfl) ?_
      rintro status t ⟨valid,allowed,sift⟩
      rw [swap_] at sift
      cases status with
      | false => exact At.finish (g.heap_.site 17) (args v t) rfl ⟨t,rfl,rfl,valid,allowed,.refused sift⟩
      | true =>
        refine At.jump (g.heap_.site 15) ?_
        apply At.weaken (At.rebase (extract valid (k := j) (by omega)) rfl)
        rintro ret out last ⟨outData,mem_,same,live,permit,more⟩
        exact ⟨outData,mem_,same,live,permit,.step sift more⟩
  · intro small
    exact At.finish (g.heap_.site 16) (args v data) rfl ⟨data,rfl,rfl,ready,by simp,.done (by omega)⟩

include a in
private theorem build {data : Storage} {k : Nat} (ready : v.ready data) (bound : k < UInt64.size) (b : Bank) :
    PC g pol 5 m (building v data k b) (v.exit m (args v) (HeapFrom w.order v.n k (v.read data))) := by
  refine At.zero (g.heap_.site 5) k.toUInt64 rfl ?_ ?_
  · intro h
    have same : k = 0 := by simpa [UInt64.toNat_ofNat_of_lt' bound] using congrArg UInt64.toNat h
    subst k
    refine At.write (g.heap_.site 9) 9 v.n.toUInt64 rfl ?_
    apply At.weaken (At.rebase (extract g a ready (Nat.le_refl _)) rfl)
    rintro ret out last ⟨outData,mem_,same,live,permit,more⟩
    exact ⟨outData,mem_,same,live,permit,.extract .done more⟩
  · intro h
    cases k with
    | zero => exact (h rfl).elim
    | succ j =>
      have next : j < UInt64.size := by omega
      refine At.compute (g.heap_.site 6) 7 (dec j) rfl ?_
      refine resumeData (w := w) g.sift (g.heap_.site 7) (Descend.run g a ready (Nat.le_refl _) next) rfl (fun _ => rfl) ?_
      rintro status t ⟨valid,allowed,sift⟩
      cases status with
      | false => exact At.finish (g.heap_.site 17) (args v t) rfl ⟨t,rfl,rfl,valid,allowed,.refused (.refused sift)⟩
      | true =>
        refine At.jump (g.heap_.site 8) ?_
        apply At.weaken (At.rebase (build valid next) rfl)
        rintro ret out last ⟨outData,mem_,same,live,permit,more⟩
        exact ⟨outData,mem_,same,live,permit,.before sift more⟩

include a in
theorem run (ready : v.ready data) :
    Produces p pol (Machine.frame g.heap.proc (args v data)) m (v.exit m (args v) (HeapSort w.order v.n (v.read data))) := by
  refine beginWorker g.heap_ (s := entry v data Bank.empty) (n := 13) ?_ (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.write (g.heap_.site 0) 11 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.heap_.site 1) 12 (v.pos v.n).toUInt64 rfl ?_
  refine At.compute (g.heap_.site 2) 6 (v.distance v.n) rfl ?_
  refine At.compute (g.heap_.site 3) 7 (half v.sized) rfl ?_
  refine At.write (g.heap_.site 4) 8 0 rfl ?_
  exact At.rebase (build g a ready (Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) v.sized)) rfl

end Fallback

end Unstable

end ViveProofs.Libraries.Resident
