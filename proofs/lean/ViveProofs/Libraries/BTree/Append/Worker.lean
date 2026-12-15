-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Open
import ViveProofs.Libraries.BTree.Append.Round
import ViveProofs.Libraries.BTree.Memory
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Passes

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)

def post (t : Trees) (pol : RunPolicy) (m : Memory) : Post := fun ok vals out =>
  ∃ a b, vals = args a b ∧ Outcome t pol m ok a b out

private theorem allocated {t : Trees} (g : Layout p q t.a.projection) (fit : Room t)
    (l : 0<t.a.n) (r : 0<t.b.n) (small : t.a.n+t.b.n < UInt64.size)
    (receipt : Vacancy.Allocation.Receipt pol start (capacity t) true mem) (buf : Buffer t start) :
    Runs p pol q mem (post t pol start) 16 (receiving t buf.base) := by
  have size : t.a.n+t.b.n ≤ buf.dense.cells.size := by
    change t.a.n+t.b.n ≤ buf.base.cells.size
    rw [buf.size]; exact Nat.le_max_left ..
  have begin_ : History t buf.dense mem 0 0 buf.dense mem := .nil buf.zero buf.order size
  have walk : Round p pol q (post t pol start) t buf.base 0 0 buf.dense mem := by
    refine merge g ?_ begin_
    intro out after stream a b
    have enough : 40+5*out.n ≤ buf.base.nodes.size := by
      have := stream.progress.bound
      have := buf.space
      have : t.a.n+t.b.n ≤ capacity t := Nat.le_max_left ..
      omega
    refine finish g fit buf.base out enough a b ?_
    intro h w stop spare built saved
    exact ⟨_,_,rfl,.merged l r small receipt buf stream built saved⟩
  exact openBoth g fit buf walk.start

private theorem added (a : i < UInt64.size) (b : j < UInt64.size) :
    i.toUInt64 ≤ (i+j).toUInt64 ↔ i+j < UInt64.size := by
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' a,UInt64.toNat_ofNat']
  have size : UInt64.size = 18446744073709551616 := rfl
  omega

/-- Reserve before consuming either input. All later reads, writes
    and the dense index rebuild fit that one reservation. -/
theorem worker {t : Trees} (g : Layout p q t.a.projection) (fit : Room t) :
    Produces p pol (Machine.frame q (args t.a t.b)) m (post t pol m) := by
  let init := (Bank.empty.set 0 (some t.a.object)).set 1 (some t.b.object)
  have fresh : args t.a t.b ++ Array.replicate 43 none = packed 45 init := by
    refine Traversal.initialSlots (n:=2) _ init rfl ?_ 43
    intro k low
    simp [init,Bank.empty,Bank.set,show 0≠k by omega,show 1≠k by omega]
  obtain ⟨_,countB⟩ := Length.count (p:=p) (pol:=pol) (m:=m) g.count t.b
  refine Produces.start g.body (n:=45) (s:=init) ?_ fresh
  refine At.write (g.body.site 0) 37 0 rfl ?_
  refine At.borrow (g.body.site 1) t.b.object rfl ?_
  refine At.call g.length (g.body.site 2) (·.set 3 (reg t.b.n)) countB rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 90) 2 rfl ?_
  refine testZero (g.body.site 3) t.b.fit rfl ?_ ?_
  · intro empty
    exact At.finish (g.body.site 4) (args t.a t.b) rfl ⟨_,_,rfl,.unchanged empty⟩
  intro right
  obtain ⟨_,countA⟩ := Length.count (p:=p) (pol:=pol) (m:=m) g.count t.a
  refine At.borrow (g.body.site 5) t.a.object rfl ?_
  refine At.call g.length (g.body.site 6) (·.set 5 (reg t.a.n)) countA rfl (restore_set rfl) ?_
  refine At.clear (g.body.site 91) 4 rfl ?_
  refine testZero (g.body.site 7) t.a.fit rfl ?_ ?_
  · intro empty
    refine Resident.Stable.move (val:=t.b.object) (g.body.site 8) rfl ?_
    refine Resident.Stable.move (val:=t.a.object) (g.body.site 9) rfl ?_
    refine Resident.Stable.move (val:=t.b.object) (g.body.site 10) rfl ?_
    refine Resident.Stable.move (val:=t.a.object) (g.body.site 11) rfl ?_
    exact At.finish (g.body.site 12) (args t.b t.a) rfl ⟨_,_,rfl,.swapped empty (by omega)⟩
  intro left
  refine At.bin (g.body.site 13) (add t.a.n t.b.n) rfl ?_
  refine At.branch (g.body.site 14) (t.a.n.toUInt64 ≤ (t.a.n+t.b.n).toUInt64) rfl ?_ ?_
  · intro ok
    have size := (added t.a.fit t.b.fit).mp ok
    obtain ⟨_,yes,mem,ran,receipt⟩ := Vacancy.Init.worker (pol:=pol) (m:=m) g.allocate size
    cases yes with
    | false =>
      refine At.call g.init (g.body.site 15) id ran rfl (restore_keep rfl) ?_
      exact At.finish (g.body.site 89) (args t.a t.b) rfl ⟨_,_,rfl,.denied (by omega) (by omega) size receipt⟩
    | true =>
      let buf := Buffer.fresh t size receipt
      refine At.call g.init (g.body.site 15) (·.set 9 (some buf.base.object)) ran rfl (restore_set rfl) ?_
      exact At.rebase (allocated g fit (by omega) (by omega) size receipt buf) rfl
  intro no
  have large : UInt64.size ≤ t.a.n+t.b.n := Nat.le_of_not_gt (fun h => no ((added t.a.fit t.b.fit).mpr h))
  exact At.finish (g.body.site 89) (args t.a t.b) rfl ⟨_,_,rfl,.overflow large⟩

end ViveProofs.Libraries.BTree.Append
