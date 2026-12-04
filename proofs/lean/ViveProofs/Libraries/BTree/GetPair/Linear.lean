-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.GetPair.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace GetPair

open Resident (dropRef)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {v : Arena} {x : Lookup v}
  {a l h i : Nat} (g : Layout p q v.projection) {t : Node v a l h}
variable (down : Descend p pol q m x t)

include g down

private theorem test (active : i < t.count-1) (range : x.linear t i) (tag : Rank v.order (v.key (t.rank i)) x.needle r)
    (again : x.linear t (i+1) → ∀ s, PC p pol q m x 18 (scan x t (i+1) s)) (s : Bank) :
    PC p pol q m x 21 (hit (scan x t i s) v (t.rank i) r) := by
  have low : i < t.count := by omega
  refine At.eq (g.body.site 21) r rfl ?_ ?_
  · intro eq
    exact At.rebase (found g (x.hit (t.points low).rank (eq ▸ tag))) rfl
  · intro ne
    refine dropRef (g.body.site 22) (v.pair (t.rank i)) rfl ?_
    refine At.zero (g.body.site 23) r rfl ?_ ?_
    · intro eq
      refine At.compute (g.body.site 24) 9 (inc i) rfl (At.jump (g.body.site 25) ?_)
      exact At.rebase (again (x.step range low (eq ▸ tag))) rfl
    · intro nz
      have eq : r = 2 := by rcases tag.values with z|e|two; exact (nz z).elim; exact (ne e).elim; exact two
      exact At.rebase (down _ (Nat.le_of_lt low) (x.select range low (eq ▸ tag))) rfl

private theorem loop (i : Nat) (low : i < t.count) (range : x.linear t i) (s : Bank) : PC p pol q m x 18 (scan x t i s) := by
  have fit : t.count < UInt64.size := Nat.lt_of_le_of_lt t.width (by decide)
  refine At.lt (g.body.site 18) (Nat.lt_trans low fit) (show t.count-1 < UInt64.size by omega) rfl rfl ?_ ?_
  · intro more
    obtain ⟨_,r,ran,tag⟩ := Probe.worker (v:=v) (pol:=pol) (m:=m) g.pick x.ready (t.points low) (s 8)
    refine At.compute (g.body.site 19) 10 (add (a+1) i) rfl ?_
    refine At.call g.probe (g.body.site 20) (fun s => (s.set 2 (ref (v.pair (t.rank i)))).put 8 r) ran rfl
      (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) rfl) ?_
    exact At.rebase (test g down more range tag (loop (i+1) (by omega))) rfl
  · intro no
    exact At.rebase (down _ (Nat.le_of_lt low) (x.endLinear range low (by omega))) rfl
termination_by t.count-i

variable (ne : t.count ≠ 0) (part : x.between l h)
include ne part

private theorem choose (tag : Rank v.order (v.key (t.rank (t.count-1))) x.needle r) (s : Bank) :
    PC p pol q m x 11 (hit (node x t 0 s) v (t.rank (t.count-1)) r) := by
  let last := t.count-1
  have low : last < t.count := by omega
  refine At.eq (g.body.site 11) r rfl ?_ ?_
  · intro eq
    exact At.rebase (found g (x.hit (t.points low).rank (eq ▸ tag))) rfl
  · intro neq
    refine dropRef (g.body.site 12) (v.pair (t.rank last)) rfl ?_
    refine At.zero (g.body.site 13) r rfl ?_ ?_
    · intro eq
      refine At.write (g.body.site 14) 9 t.count.toUInt64 rfl (At.jump (g.body.site 15) ?_)
      exact At.rebase (down _ (Nat.le_refl _) (x.lastChild part ne (eq ▸ tag))) rfl
    · intro nz
      have eq : r = 2 := by rcases tag.values with z|e|two; exact (nz z).elim; exact (neq e).elim; exact two
      have sub_ : t.count.toUInt64 - 1 = last.toUInt64 := by rw [show t.count=last+1 by omega,dec]
      refine At.compute (g.body.site 16) 11 sub_ rfl ?_
      refine At.compute (g.body.site 17) 12 (inc a) rfl ?_
      exact At.rebase (loop g down 0 (by omega) (x.firstLinear part (eq ▸ tag))) rfl

theorem last (s : Bank) : PC p pol q m x 9 (node x t 0 s) := by
  let j := t.rank (t.count-1)
  have pos : v.Points (a+t.count) j := by
    simpa [show a+1+(t.count-1) = a+t.count by omega] using t.points (i:=t.count-1) (by omega)
  obtain ⟨_,r,ran,tag⟩ := Probe.worker (v:=v) (pol:=pol) (m:=m) g.pick x.ready pos (s 8)
  refine At.compute (g.body.site 9) 10 (add a t.count) rfl ?_
  refine At.call g.probe (g.body.site 10) (fun s => (s.set 2 (ref (v.pair j))).put 8 r) ran rfl
    (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) rfl) ?_
  exact At.rebase (choose g down ne part tag) rfl

end GetPair

end ViveProofs.Libraries.BTree
