-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Cells
import Vive.Core.Reference.Library.Sparse.Encoding

/-! The generic sweep consumes every resident word in physical
    order. Releasing a scalar preserves memory. The sparse
    allocation remains available at its full original size. -/
namespace Vive.Core.Reference.Library.WordSet.Clear

open WordDeque (Image)
private def row (t : Table) := Sparse.encode t.slots Value.word (t.cap-t.top)
private theorem qty (t : Table) : Sparse.count (row t)=t.len := Sparse.quantity ..
private theorem width (t : Table) (le : t.top ≤ t.cap) : (row t).length=t.cap := by
  rw [row,Sparse.extent]; exact Nat.add_sub_of_le le
private theorem form (t : Table) (le : t.top ≤ t.cap) : Sparse.cells 0 (row t)=t.row.cells := by
  apply Array.ext
  · simp [width t le]; rfl
  intro i a b
  have ok : i<t.row.cap := by simpa using b
  rw [t.row.atIndex _ ok]
  have x : (Sparse.cells 0 (row t))[i]?=some ((t.row.cell i).map Value.word) := by
    change (row t).toArray[i]?=some (t.slots[i]?.join.map Value.word)
    by_cases lt : i<t.slots.length
    · rw [row,Sparse.encode,List.getElem?_toArray,List.getElem?_append_left (by simpa),List.getElem?_map,
          getElem?_pos t.slots _ lt]; rfl
    · have k : i<t.cap := ok
      have h : i-t.slots.length<t.cap-t.top := by unfold Table.top; omega
      simp [row,Sparse.encode,List.getElem?_append,lt,h,getElem?_neg t.slots i lt]
  rwa [getElem?_pos (Sparse.cells 0 (row t)) i a,Option.some.injEq] at x
private theorem phys (t : Table) (le : t.top ≤ t.cap) : Sparse.entry 0 (row t)=t.row.storage := by
  rw [Sparse.entry,form t le,qty]; rfl

theorem sweeps {t : Table} (c : Sparse.Sweep.Certificate q) (h : t.Valid) :
    Returns p policy (7*t.len+5) (Machine.frame q #[some t.row.storage]) m true #[some (Image.empty t.cap).storage] m := by
  have fit : (row t).length<2^64 := by rw [width t h.extent]; exact cap_fit h.fits
  have run := c.sweeps (p:=p) (policy:=policy) (m:=m) fit
  have final : Sparse.dispose (row t) m=m := Sparse.inert _ _ _ _ (fun _ _ => by simp [release])
  rw [Sparse.cost,qty,width _ h.extent,phys _ h.extent,final,Sparse.blank,←Image.empty_cells] at run
  exact run

end Vive.Core.Reference.Library.WordSet.Clear
