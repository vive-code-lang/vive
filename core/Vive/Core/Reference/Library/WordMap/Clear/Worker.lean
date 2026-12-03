-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Scan
import Vive.Core.Reference.Library.WordMap.Storage
import Vive.Core.Reference.Library.Sparse.Encoding

/-! A word map specializes the shared sparse sweep to pairs with
    a cached digest. Releasing those word records preserves memory. -/
namespace Vive.Core.Reference.Library.WordMap.Clear.Sweep
open Machine
variable {t : Table}

abbrev Certificate (proc : CheckedProc) := Sparse.Sweep.Certificate proc
def certify? [DecidableEq Instr] (q : CheckedProc) := Sparse.Sweep.certify? q
def args (t : Table) := #[some t.storage]
def output (t : Table) := args (Table.blank t.width)
def budget (t : Table) := 7*t.len+5

private def row (t : Table) := Sparse.encode t.cells.toList Pair.record 0
private theorem size (t : Table) : (row t).length=t.width := by simp [row,Sparse.extent,Table.width]
private theorem qty (t : Table) : Sparse.count (row t)=t.len := Sparse.quantity ..
private theorem phys (t : Table) : Sparse.entry 0 (row t)=t.storage := by
  rw [Sparse.entry,qty]
  simp [Sparse.cells,Sparse.pad,row,Sparse.encode,Table.storage,Table.buckets,←List.map_toArray]

theorem Certificate.sweeps (c : Certificate q) (fit : t.width < 2^64) :
    Returns p policy (budget t) (frame q (args t)) m true (output t) m := by
  have small : (row t).length < 2^64 := by rw [size]; exact fit
  have run := Sparse.Sweep.Certificate.sweeps (p:=p) (policy:=policy) (m:=m) c small
  have final : Sparse.dispose (row t) m=m := Sparse.inert _ _ _ _ Pair.trivial
  rw [Sparse.cost,qty,size,phys,final,Sparse.blank,←Table.blank_storage] at run
  exact run

end Vive.Core.Reference.Library.WordMap.Clear.Sweep
