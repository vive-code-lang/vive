-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Owners.Model
import Vive.Core.Reference.Library.VectorDedup.Natural.Execution

namespace Vive.Core.Reference.Library.VectorDedup.Owners
open OwnerKey (Key)

structure Certificate (p : Checked) (q : CheckedProc) where
  worker : Natural.Certificate p q
  equal : OwnerKey.Equal.Certificate worker.cmp.proc

private def fuel (ks : List Key) := (ks.map (fun y => 6*y.cells.size+7)).sum

private theorem budget (ks : List Key) : fuel ks + 12*ks.length ≤ 19*size ks := by
  induction ks with
  | nil => decide
  | cons x xs ih =>
    simp only [fuel,size,List.map_cons,List.length_cons,List.sum_cons] at *
    omega

/-- Compare each new resident once. Its payload bounds this comparison
    even if the previous survivor owns a different allocation. -/
theorem Certificate.executes (c : Certificate p q) (r : Input) :
    (spec r).runs p q (7+19*size r.keys) := by
  have fit : (r.keys.map Key.owner).length < UInt64.size := by simpa using r.fits
  have cmp : Natural.Reads c.worker.cmp r.policy Key.owner Key.same (fun _ => True)
      (fun y n => n = 6*y.cells.size+7) :=
    fun _ x y _ _ => ⟨_,c.equal.compares x y 1,rfl⟩
  obtain ⟨ticks,walk_,prices⟩ := cmp.walk r.mem (xs:=r.keys) (fun _ _ => True.intro)
  have used : ticks = fuel r.keys.tail := prices.fixed
  have cost : fuel r.keys.tail ≤ fuel r.keys := by
    cases r.keys <;> simp [fuel]
  have limit := budget r.keys
  exact (c.worker.executes r.cap fit walk_).extend (by rw [List.length_map];omega)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation spec p q) := do
  let worker ← Natural.read? p q
  let cmp ← OwnerKey.Equal.certify? worker.cmp.proc
  return ⟨⟨7,19⟩,Certificate.executes ⟨worker,cmp.down⟩⟩

end Vive.Core.Reference.Library.VectorDedup.Owners
