-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Calls
import ViveProofs.Libraries.IndexedSort.Model.Heap

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Descend

def args (v : View α) (start n : Nat) : Slots := #[v.slot,reg (v.pos 0),reg start,reg n]

private def entry (v : View α) (start n : Nat) (t : Bank) :=
  (((t.set 0 v.slot).set 1 (reg (v.pos 0))).set 2 (reg start)).set 3 (reg n)

private def state (v : View α) (start n i : Nat) (t : Bank) :=
  (((entry v start n t).set 4 none).set 5 (reg i)).set 6 (reg (n/2))

abbrev result (v : View α) (start n i : Nat) (m : Memory) :=
  v.exit (args v start n) (Sift v.order n (v.read m) i)

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v)
  {start n i j : Nat} (valid : v.ready m) (width : n ≤ v.n)

private abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.sift.proc 15

include a valid width in
private theorem parent (best : Best v.order (v.read m) n i j) (t : Bank)
    (descend : ∀ u, v.ready u → ∀ b, PC g pol 5 u (state v start n j b) (result v start n j u)) :
    PC g pol 16 m ((state v start n i t).set 7 (reg j)) (result v start n i m) := by
  have left := Nat.lt_of_lt_of_le (Nat.lt_trans best.child.higher best.inside) width
  have right := Nat.lt_of_lt_of_le best.inside width
  refine At.compute (g.sift.site 16) 11 (v.index i) rfl ?_
  refine At.compute (g.sift.site 17) 9 (v.index j) rfl ?_
  refine a.compare (g.sift.site 18) valid left right rfl (fun _ => rfl) ?_ ?_
  · intro r cmp
    refine At.zero (g.sift.site 19) r rfl ?_ ?_
    · intro low
      have cmp := cmp.lower low
      refine At.drop (g.sift.site 20) r rfl rfl ?_
      refine a.exchange (g.sift.site 21) valid left right rfl ?_ ?_
      · intro u ready swapped
        refine At.write (g.sift.site 22) 5 j.toUInt64 rfl (At.jump (g.sift.site 23) ?_)
        apply At.weaken (At.rebase (descend u ready) rfl)
        rintro ok out mem ⟨same,live,allow,rest⟩
        rw [swapped] at rest
        exact ⟨same,live,allow,.down best cmp rest⟩
      · intro h
        exact At.finish (g.sift.site 25) (args v start n) rfl ⟨rfl,valid,fun _ => h,.refused⟩
    · intro high
      have cmp := cmp.right high
      exact At.finish (g.sift.site 24) (args v start n) rfl ⟨rfl,valid,by simp,
        .done fun c ch lt => v.order.trans (best.largest c ch lt) cmp⟩
  · intro h
    exact At.finish (g.sift.site 25) (args v start n) rfl ⟨rfl,valid,fun _ => h,.refused⟩

private theorem bestLeft (inside : 2*i+1 < n)
    (ge : 2*i+2 < n → o.le (xs (2*i+2)) (xs (2*i+1))) : Best o xs n i (2*i+1) := by
  refine ⟨.inl rfl,inside,?_⟩
  rintro k (rfl|rfl) h
  · exact o.refl _
  · exact ge h

private theorem bestRight (inside : 2*i+2 < n)
    (ge : o.le (xs (2*i+1)) (xs (2*i+2))) : Best o xs n i (2*i+2) := by
  refine ⟨.inr rfl,inside,?_⟩
  rintro k (rfl|rfl) _
  · exact ge
  · exact o.refl _

include a valid width in
private theorem children (existsLeft : i < n/2) (t : Bank)
    (next : ∀ j, Best v.order (v.read m) n i j → ∀ b,
      PC g pol 16 m ((state v start n i b).set 7 (reg j)) (result v start n i m)) :
    PC g pol 6 m (state v start n i t) (result v start n i m) := by
  let l := 2*i+1
  let r := 2*i+2
  have left : l < n := by omega
  have sz : n < UInt64.size := Nat.lt_of_le_of_lt width v.sized
  have fits : r < UInt64.size := by omega
  refine At.compute (g.sift.site 6) 7 (double i) rfl ?_
  refine At.compute (g.sift.site 7) 7 (inc (2*i)) rfl ?_
  refine At.compute (g.sift.site 8) 8 (inc l) rfl ?_
  refine At.lt (g.sift.site 9) fits sz rfl rfl ?_ ?_
  · intro inside
    refine At.compute (g.sift.site 10) 9 (v.index l) rfl ?_
    refine At.compute (g.sift.site 11) 10 (v.index r) rfl ?_
    refine a.compare (g.sift.site 12) valid (Nat.lt_of_lt_of_le left width) (Nat.lt_of_lt_of_le inside width)
      rfl (fun _ => rfl) ?_ ?_
    · intro word_ cmp
      refine At.zero (g.sift.site 13) word_ rfl ?_ ?_
      · intro low
        have cmp := cmp.lower low
        refine At.write (g.sift.site 14) 7 r.toUInt64 rfl ?_
        refine At.drop (g.sift.site 15) word_ rfl rfl ?_
        exact At.rebase (next r (bestRight inside cmp)) rfl
      · intro high
        have cmp := cmp.right high
        refine At.drop (g.sift.site 15) word_ rfl rfl ?_
        exact At.rebase (next l (bestLeft left (fun _ => cmp))) rfl
    · intro h
      exact At.finish (g.sift.site 25) (args v start n) rfl ⟨rfl,valid,fun _ => h,.refused⟩
  · intro outside
    exact At.rebase (next l (bestLeft left (fun h => False.elim (outside h)))) rfl

include a width in
private theorem loop {m : Memory} {i : Nat} (valid : v.ready m) (bound : i < UInt64.size) (t : Bank) :
    PC g pol 5 m (state v start n i t) (result v start n i m) := by
  have size : n < UInt64.size := Nat.lt_of_le_of_lt width v.sized
  refine At.lt (g.sift.site 5) bound (j := n/2) (by omega) rfl rfl ?_ ?_
  · intro active
    refine children g a valid width active t ?_
    intro j best bank
    refine parent g a valid width best bank ?_
    intro u ready b
    exact loop ready (Nat.lt_trans best.inside size) b
  · intro leaf
    refine At.finish (g.sift.site 24) (args v start n) rfl ⟨rfl,valid,by simp,.done ?_⟩
    intro c child below
    unfold Child at child
    omega
termination_by n-i
decreasing_by have := best.child.higher; have := best.inside; omega

include a valid width in
theorem run (bound : i < UInt64.size) :
    Produces p pol (Machine.frame g.h.sift.proc (args v i n)) m (result v i n i m) := by
  refine Produces.start g.sift (s := entry v i n Bank.empty) (n := 15) ?_ rfl
  refine At.write (g.sift.site 0) 12 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.sift.site 1) 13 i.toUInt64 rfl ?_
  refine At.write (g.sift.site 2) 14 n.toUInt64 rfl ?_
  refine At.write (g.sift.site 3) 5 i.toUInt64 rfl ?_
  refine At.compute (g.sift.site 4) 6 (half (Nat.lt_of_le_of_lt width v.sized)) rfl ?_
  exact At.rebase (loop g a width valid bound) rfl

end Descend

namespace Fallback

def args (v : View α) : Slots := v.swapArgs 0 v.n

private def entry (v : View α) (t : Bank) := ((t.set 0 v.slot).set 1 (reg (v.pos 0))).set 2 (reg (v.pos v.n))

private def fixed (v : View α) (t : Bank) :=
  (((entry v t).set 3 (reg v.n)).put 5 0).set 8 (reg (v.pos 0))

private def building (v : View α) (k : Nat) (t : Bank) := (fixed v t).set 4 (reg k)
private def removing (v : View α) (k : Nat) (t : Bank) := (fixed v t).set 6 (reg k)

private abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.heap.proc 10

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v)

include a in
private theorem extract {m : Memory} {k : Nat} (ready : v.ready m) (bound : k ≤ v.n) (b : Bank) :
    PC g pol 10 m (removing v k b) (v.exit (args v) (Extract v.order k (v.read m))) := by
  have fits := Nat.lt_of_le_of_lt bound v.sized
  refine At.lt (g.heap.site 10) (i := 1) (by decide) fits rfl rfl ?_ ?_
  · intro high
    cases k with
    | zero => omega
    | succ j =>
      refine At.compute (g.heap.site 11) 6 (dec j) rfl ?_
      refine At.compute (g.heap.site 12) 7 (v.index j) rfl ?_
      refine a.exchange (g.heap.site 13) ready (i := 0) (j := j) (by omega) (by omega) rfl ?_ ?_
      · intro u ok swap_
        refine At.resume g.h.sift (g.heap.site 14) (Descend.run g a ok (n := j) (i := 0) (by omega) (by decide)) rfl ?_
        intro status t valid allowed sift
        rw [swap_] at sift
        cases status with
        | false => exact At.finish (g.heap.site 17) (args v) rfl ⟨rfl,valid,allowed,.refused sift⟩
        | true =>
          refine At.jump (g.heap.site 15) ?_
          apply At.weaken (At.rebase (extract valid (k := j) (by omega)) rfl)
          rintro ret out last ⟨rfl,live,permit,more⟩
          exact ⟨rfl,live,permit,.step sift more⟩
      · intro can
        exact At.finish (g.heap.site 17) (args v) rfl ⟨rfl,ready,fun _ => can,.refuse⟩
  · intro small
    exact At.finish (g.heap.site 16) (args v) rfl ⟨rfl,ready,by simp,.done (by omega)⟩

include a in
private theorem build {m : Memory} {k : Nat} (ready : v.ready m) (bound : k < UInt64.size) (b : Bank) :
    PC g pol 5 m (building v k b) (v.exit (args v) (HeapFrom v.order v.n k (v.read m))) := by
  refine At.zero (g.heap.site 5) k.toUInt64 rfl ?_ ?_
  · intro h
    have same : k = 0 := by simpa [UInt64.toNat_ofNat_of_lt' bound] using congrArg UInt64.toNat h
    subst k
    refine At.write (g.heap.site 9) 6 v.n.toUInt64 rfl ?_
    apply At.weaken (At.rebase (extract g a ready (Nat.le_refl _)) rfl)
    rintro ret out last ⟨same,live,permit,more⟩
    exact ⟨same,live,permit,.extract .done more⟩
  · intro h
    cases k with
    | zero => exact (h rfl).elim
    | succ j =>
      have next : j < UInt64.size := by omega
      refine At.compute (g.heap.site 6) 4 (dec j) rfl ?_
      refine At.resume g.h.sift (g.heap.site 7) (Descend.run g a ready (Nat.le_refl _) next) rfl ?_
      intro status t valid allowed sift
      cases status with
      | false => exact At.finish (g.heap.site 17) (args v) rfl ⟨rfl,valid,allowed,.refused (.refused sift)⟩
      | true =>
        refine At.jump (g.heap.site 8) ?_
        apply At.weaken (At.rebase (build valid next) rfl)
        rintro ret out last ⟨same,live,permit,more⟩
        exact ⟨same,live,permit,.before sift more⟩

include a in
theorem run (ready : v.ready m) :
    Produces p pol (Machine.frame g.h.heap.proc (args v)) m (v.exit (args v) (HeapSort v.order v.n (v.read m))) := by
  refine Produces.start g.heap (s := entry v Bank.empty) (n := 10) ?_ rfl
  refine At.write (g.heap.site 0) 8 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.heap.site 1) 9 (v.pos v.n).toUInt64 rfl ?_
  refine At.compute (g.heap.site 2) 3 (v.distance v.n) rfl ?_
  refine At.compute (g.heap.site 3) 4 (half v.sized) rfl ?_
  refine At.write (g.heap.site 4) 5 0 rfl ?_
  exact At.rebase (build g a ready (Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) v.sized)) rfl

end Fallback

end ViveProofs.Libraries.IndexedSort
