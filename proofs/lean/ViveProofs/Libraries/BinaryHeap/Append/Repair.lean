-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Extend

namespace ViveProofs.Libraries.BinaryHeap.Append.Extend

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
variable {q : CheckedProc} {pol : RunPolicy} {m : Memory} {P : Post}

abbrev Done (a b : HeapAt k) (m : Memory) (P : Post) := ∀ xs i,
  Repaired k (total a b) (collect a.xs b.xs) xs → P true (completed a b xs i) m

private theorem climb (g : Layout p q k) (a b : HeapAt k) (fit : total a b<UInt64.size)
    (finish : Done a b m P) : Runs p pol q m P 7 (working a b (collect a.xs b.xs) #[] a.xs.size) := by
  let n := total a b
  let base := collect a.xs b.xs
  have size : base.size=n := count _ _
  have go : ∀ d i (ys : Storage), d+i=n → ys.size=n → Ready k ys → Heap k.order (contents ys) 0 i →
      Moves n (contents base) (contents ys) → Runs p pol q m P 7 (working a b ys #[] i) := by
    intro d
    induction d with
    | zero =>
      intro i ys eq width ready order moves s
      have end_ : i=n := by omega
      subst i
      refine At.lt (g.body.site 7) fit fit rfl rfl (by omega) ?_
      intro _
      refine At.jump (g.body.site 12) ?_
      exact At.finish (g.body.site 14) (completed a b ys n) rfl (finish ys n ⟨width.trans size.symm,ready,moves,order⟩)
    | succ d ih =>
      intro i ys eq width ready order moves s
      have more : i<n := by omega
      obtain ⟨_,_,_,after,ran,z,j,rfl,rfl,same,moved⟩ :=
        Rise.worker (pol:=pol) (m:=m) g.rise ready (room a b) (i+1) (by omega) (.inr (by omega)) (.append order)
      subst after
      have next := ih (i+1) z (by omega) (moved.size.trans width) moved.ready moved.tree
        (moves.trans (moved.moves.extend (by omega)))
      refine At.lt (g.body.site 7) (Nat.lt_trans more fit) fit rfl rfl ?_ (by omega)
      intro _
      refine At.set (g.body.site 8) i.toUInt64 rfl ?_
      refine At.call g.climb (g.body.site 9) (fun b' => (b'.set 0 (some (.buffer (room a b) z))).set 7 (reg j))
        ran rfl (restore_pair rfl) ?_
      refine At.bin (g.body.site 10) (add i 1) rfl (At.jump (g.body.site 11) ?_)
      exact At.rebase next rfl
  obtain ⟨ready,order⟩ := combined a b fit
  exact go b.xs.size a.xs.size base (Nat.add_comm ..) size ready order .same

theorem repair (g : Layout p q k) (a b : HeapAt k) (fit : total a b<UInt64.size)
    (finish : Done a b m P) : Runs p pol q m P 5 (working a b (collect a.xs b.xs) #[] a.xs.size) := by
  intro s
  have lt : a.xs.size/8<UInt64.size := by have:=a.ordered.width;omega
  refine At.bin (g.body.site 5) (shifted a.ordered.width 3 (by decide)) rfl ?_
  refine Resident.testLE (g.body.site 6) b.ordered.width lt rfl rfl ?_ ?_
  · exact fun _ => At.rebase (climb g a b fit finish) rfl
  intro _
  obtain ⟨_,_,_,after,ran,ys,rfl,rfl,eq,change,built⟩ :=
    Range.build (pol:=pol) (m:=m) (b:=0) (cap:=room a b) (n:=total a b) g.build (combined a b fit).1
      (by rw [count];exact Nat.le_refl _)
  subst after
  refine At.call g.heap (g.body.site 13) (·.set 0 (some (.buffer (room a b) ys))) ran rfl (restore_set rfl) ?_
  exact At.finish (g.body.site 14) (completed a b ys a.xs.size) rfl
    (finish _ _ ⟨change.size,change.ready,built.moves,built.heap .empty rfl⟩)

end ViveProofs.Libraries.BinaryHeap.Append.Extend
