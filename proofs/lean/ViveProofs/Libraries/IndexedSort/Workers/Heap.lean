-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Mutable
import ViveProofs.Libraries.IndexedSort.Model.Heap

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Mutable

structure HeapLayout (p : Checked) (row : Receiver) where
  cmp : Target p
  swapAt : Target p
  sift : Target p
  heap : Target p
  sift_ : Body sift.proc (siftBody row.inputs row.storage cmp.name swapAt.name) 9
  heap_ : Body heap.proc (heapBody row.inputs row.storage sift.name swapAt.name) 5

variable {α σ : Type} {row : Receiver}

namespace Descend

def args (row : Receiver) (v : Range α σ) (start n : Nat) (data : σ) : Slots :=
  row.args (v.root data) ++ #[reg (v.pos 0),reg start,reg n]

private def entry (row : Receiver) (v : Range α σ) (data : σ) (start n : Nat) (t : Bank) :=
  (((row.bank (v.root data) t).set row.size (reg (v.pos 0))).set (row.size+1) (reg start)).set (row.size+2) (reg n)

private def state (row : Receiver) (v : Range α σ) (data : σ) (start n i : Nat) (t : Bank) :=
  ((entry row v data start n t).set (row.size+3) (reg i)).set (row.size+4) (reg (n/2))

private def picked (row : Receiver) (v : Range α σ) (data : σ) (start n i j : Nat) (t : Bank) :=
  ((state row v data start n i t).set (row.size+5) (reg j)).set (row.size+7) (reg (v.pos j))

abbrev result (row : Receiver) (v : Range α σ) (start n i : Nat) (data : σ) :=
  v.exit (args row v start n) (Sift v.order n (v.read data) i)

variable {data : σ} {v : Range α σ} (g : HeapLayout p row) (a : Access v row g.cmp g.swapAt pol)
  {start n i j : Nat} (valid : v.ready data) (width : n ≤ v.n)

private abbrev PC (g : HeapLayout p row) (pol : RunPolicy) := At p pol g.sift.proc (row.size+12)

include a valid width in
private theorem parent (best : Best v.order (v.read data) n i j) (t : Bank)
    (descend : ∀ u, v.ready u → ∀ b, PC g pol 2 (v.mem u) (state row v u start n j b) (result row v start n j u)) :
    PC g pol 14 (v.mem data) (picked row v data start n i j t) (result row v start n i data) := by
  have left := Nat.lt_of_lt_of_le (Nat.lt_trans best.child.higher best.inside) width
  have right := Nat.lt_of_lt_of_le best.inside width
  refine At.bin (g.sift_.site 14) (v.index i) slots_rfl ?_
  refine At.clear (g.sift_.site 15) (row.size+11) slots_rfl ?_
  refine a.compare (g.sift_.site 16) valid left right slots_rfl (fun _ => slots_rfl) ?_ ?_
  · intro r cmp
    refine At.zero (g.sift_.site 17) r slots_rfl ?_ ?_
    · intro low
      have cmp := cmp.lower low
      refine a.exchange (g.sift_.site 19) valid left right slots_rfl (fun _ => slots_rfl) ?_ ?_
      rotate_left
      · intro denied
        exact At.finish (g.sift_.site 23) (args row v start n data) slots_rfl
          ⟨data,rfl,rfl,valid,fun _ => denied,.refused⟩
      intro u ready swapped
      refine At.set (g.sift_.site 20) j.toUInt64 slots_rfl (At.jump (g.sift_.site 21) ?_)
      apply At.weaken (At.rebase (descend u ready) slots_rfl)
      rintro ok out mem ⟨outData,mem_,same,live,allow,rest⟩
      rw [swapped] at rest
      exact ⟨outData,mem_,same,live,allow,.down best cmp rest⟩
    · intro high
      have cmp := cmp.right high
      refine At.jump (g.sift_.site 18) ?_
      exact At.finish (g.sift_.site 22) (args row v start n data) slots_rfl ⟨data,rfl,rfl,valid,by simp,
        .done fun c ch lt => v.order.trans (best.largest c ch lt) cmp⟩
  · intro h
    exact At.finish (g.sift_.site 23) (args row v start n data) slots_rfl ⟨data,rfl,rfl,valid,fun _ => h,.refused⟩

include a valid width in
set_option maxHeartbeats 400000 in
private theorem children (existsLeft : i < n/2) (t : Bank)
    (next : ∀ j, Best v.order (v.read data) n i j → ∀ b,
      PC g pol 14 (v.mem data) (picked row v data start n i j b) (result row v start n i data)) :
    PC g pol 3 (v.mem data) (state row v data start n i t) (result row v start n i data) := by
  let l := 2*i+1
  let r := 2*i+2
  have left : l < n := by omega
  have sz : n < UInt64.size := Nat.lt_of_le_of_lt width v.sized
  have fits : r < UInt64.size := by omega
  refine At.bin (g.sift_.site 3) (double i) slots_rfl ?_
  refine At.bin (g.sift_.site 4) (inc (2*i)) slots_rfl ?_
  refine At.bin (g.sift_.site 5) (inc l) slots_rfl ?_
  refine At.bin (g.sift_.site 6) (v.index l) slots_rfl ?_
  refine At.lt (g.sift_.site 7) fits sz slots_rfl slots_rfl ?_ ?_
  · intro inside
    refine At.bin (g.sift_.site 8) (v.index r) slots_rfl ?_
    refine At.clear (g.sift_.site 9) (row.size+9) slots_rfl ?_
    refine a.compare (g.sift_.site 10) valid (Nat.lt_of_lt_of_le left width) (Nat.lt_of_lt_of_le inside width)
      slots_rfl (fun _ => slots_rfl) ?_ ?_
    · intro word_ cmp
      refine At.zero (g.sift_.site 11) word_ slots_rfl ?_ ?_
      · intro low
        have cmp := cmp.lower low
        refine At.set (g.sift_.site 12) r.toUInt64 slots_rfl ?_
        refine At.set (g.sift_.site 13) (v.pos r).toUInt64 slots_rfl ?_
        exact At.rebase (next r (Best.right inside cmp)) slots_rfl
      · intro high
        have cmp := cmp.right high
        exact At.rebase (next l (Best.left left (fun _ => cmp))) slots_rfl
    · intro h
      exact At.finish (g.sift_.site 23) (args row v start n data) slots_rfl ⟨data,rfl,rfl,valid,fun _ => h,.refused⟩
  · intro outside
    exact At.rebase (next l (Best.left left (fun h => False.elim (outside h)))) slots_rfl

include a width in
private theorem loop {data : σ} {i : Nat} (valid : v.ready data) (bound : i < UInt64.size) (t : Bank) :
    PC g pol 2 (v.mem data) (state row v data start n i t) (result row v start n i data) := by
  have size : n < UInt64.size := Nat.lt_of_le_of_lt width v.sized
  refine At.lt (g.sift_.site 2) bound (j := n/2) (by omega) slots_rfl slots_rfl ?_ ?_
  · intro active
    refine children g a valid width active t ?_
    intro j best bank
    refine parent g a valid width best bank ?_
    intro u ready b
    exact loop ready (Nat.lt_trans best.inside size) b
  · intro leaf
    refine At.finish (g.sift_.site 22) (args row v start n data) slots_rfl ⟨data,rfl,rfl,valid,by simp,.done ?_⟩
    intro c child below
    unfold IndexedSort.Child at child
    omega
termination_by n-i
decreasing_by have := best.child.higher; have := best.inside; omega

include a valid width in
theorem run (bound : i < UInt64.size) :
    Produces p pol (Machine.frame g.sift.proc (args row v i n data)) (v.mem data) (result row v i n i data) := by
  refine Produces.start g.sift_ (s := entry row v data i n Bank.empty) (n := row.size+12) ?_ slots_rfl
  refine At.set (g.sift_.site 0) i.toUInt64 slots_rfl ?_
  refine At.bin (g.sift_.site 1) (half (Nat.lt_of_le_of_lt width v.sized)) slots_rfl ?_
  exact loop g a width valid bound Bank.empty

end Descend

namespace Fallback

def args (row : Receiver) (v : Range α σ) (data : σ) : Slots :=
  row.args (v.root data) ++ #[reg (v.pos 0),reg (v.pos v.n)]

private def entry (row : Receiver) (v : Range α σ) (data : σ) (t : Bank) :=
  ((row.bank (v.root data) t).set row.size (reg (v.pos 0))).set (row.size+1) (reg (v.pos v.n))

private def fixed (row : Receiver) (v : Range α σ) (data : σ) (t : Bank) :=
  ((entry row v data t).set (row.size+2) (reg v.n)).put (row.size+4) 0

private def building (row : Receiver) (v : Range α σ) (data : σ) (k : Nat) (t : Bank) :=
  (fixed row v data t).set (row.size+3) (reg k)

private def removing (row : Receiver) (v : Range α σ) (data : σ) (k : Nat) (t : Bank) :=
  (fixed row v data t).set (row.size+5) (reg k)

private abbrev PC (g : HeapLayout p row) (pol : RunPolicy) := At p pol g.heap.proc (row.size+7)

variable {data : σ} {v : Range α σ} (g : HeapLayout p row) (a : Access v row g.cmp g.swapAt pol)

include a in
private theorem extract {data : σ} {k : Nat} (ready : v.ready data) (bound : k ≤ v.n) (b : Bank) :
    PC g pol 8 (v.mem data) (removing row v data k b) (v.exit (args row v) (Extract v.order k (v.read data))) := by
  have fits := Nat.lt_of_le_of_lt bound v.sized
  refine At.lt (g.heap_.site 8) (i := 1) (by decide) fits slots_rfl slots_rfl ?_ ?_
  · intro high
    cases k with
    | zero => omega
    | succ j =>
      refine At.bin (g.heap_.site 9) (dec j) slots_rfl ?_
      refine At.bin (g.heap_.site 10) (v.index j) slots_rfl ?_
      refine a.exchange (g.heap_.site 11) ready (i := 0) (j := j) (by omega) (by omega)
        slots_rfl (fun _ => slots_rfl) ?_ ?_
      rotate_left
      · intro denied
        exact At.finish (g.heap_.site 15) (args row v data) slots_rfl ⟨data,rfl,rfl,ready,fun _ => denied,.refuse⟩
      intro u ok swap_
      refine resume (r := row) (v := v) g.sift (g.heap_.site 12)
        (Descend.run g a ok (n := j) (i := 0) (by omega) (by decide)) slots_rfl (fun _ => slots_rfl) ?_
      rintro status t ⟨valid,allowed,sift⟩
      rw [swap_] at sift
      cases status with
      | false => exact At.finish (g.heap_.site 15) (args row v t) slots_rfl ⟨t,rfl,rfl,valid,allowed,.refused sift⟩
      | true =>
        refine At.jump (g.heap_.site 13) ?_
        apply At.weaken (At.rebase (extract valid (k := j) (by omega)) slots_rfl)
        rintro ret out last ⟨outData,mem_,same,live,permit,more⟩
        exact ⟨outData,mem_,same,live,permit,.step sift more⟩
  · intro small
    exact At.finish (g.heap_.site 14) (args row v data) slots_rfl ⟨data,rfl,rfl,ready,by simp,.done (by omega)⟩

include a in
private theorem build {data : σ} {k : Nat} (ready : v.ready data) (bound : k < UInt64.size) (b : Bank) :
    PC g pol 3 (v.mem data) (building row v data k b) (v.exit (args row v) (HeapFrom v.order v.n k (v.read data))) := by
  refine At.zero (g.heap_.site 3) k.toUInt64 slots_rfl ?_ ?_
  · intro h
    have same : k = 0 := by simpa [UInt64.toNat_ofNat_of_lt' bound] using congrArg UInt64.toNat h
    subst k
    refine At.set (g.heap_.site 7) v.n.toUInt64 slots_rfl ?_
    apply At.weaken (At.rebase (extract g a ready (Nat.le_refl _)) slots_rfl)
    rintro ret out last ⟨outData,mem_,same,live,permit,more⟩
    exact ⟨outData,mem_,same,live,permit,.extract .done more⟩
  · intro h
    cases k with
    | zero => exact (h rfl).elim
    | succ j =>
      have next : j < UInt64.size := by omega
      refine At.bin (g.heap_.site 4) (dec j) slots_rfl ?_
      refine resume (r := row) (v := v) g.sift (g.heap_.site 5)
        (Descend.run g a ready (Nat.le_refl _) next) slots_rfl (fun _ => slots_rfl) ?_
      rintro status t ⟨valid,allowed,sift⟩
      cases status with
      | false =>
        exact At.finish (g.heap_.site 15) (args row v t) slots_rfl
          ⟨t,rfl,rfl,valid,allowed,.refused (.refused sift)⟩
      | true =>
        refine At.jump (g.heap_.site 6) ?_
        apply At.weaken (At.rebase (build valid next) slots_rfl)
        rintro ret out last ⟨outData,mem_,same,live,permit,more⟩
        exact ⟨outData,mem_,same,live,permit,.before sift more⟩

include a in
theorem run (ready : v.ready data) :
    Produces p pol (Machine.frame g.heap.proc (args row v data)) (v.mem data)
      (v.exit (args row v) (HeapSort v.order v.n (v.read data))) := by
  refine Produces.start g.heap_ (s := entry row v data Bank.empty) (n := row.size+7) ?_ slots_rfl
  refine At.bin (g.heap_.site 0) (v.distance v.n) slots_rfl ?_
  refine At.bin (g.heap_.site 1) (half v.sized) slots_rfl ?_
  refine At.set (g.heap_.site 2) 0 slots_rfl ?_
  exact At.rebase (build g a ready (Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) v.sized)) slots_rfl

end Fallback

end Mutable

namespace Fallback

def args (v : View α) : Slots := v.swapArgs 0 v.n

theorem run (g : Kernel p q) (a : Access p pol g.h v) (ready : v.ready m) :
    Produces p pol (Machine.frame g.h.heap.proc (args v)) m (v.exit (args v) (HeapSort v.order v.n (v.read m))) := by
  let layout : Mutable.HeapLayout p .view := ⟨g.h.cmp,g.h.swapAt,g.h.sift,g.h.heap,g.sift,g.heap⟩
  apply (Mutable.Fallback.run (v := v.mutable) (data := m) layout a.mutable ready).weaken
  rintro ok fields mem ⟨ys,rfl,rfl,live,allow,rule⟩
  exact ⟨rfl,live,allow,rule⟩

end Fallback

end ViveProofs.Libraries.IndexedSort
