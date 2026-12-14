-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.WordSet.Erase
import Vive.Core.Reference.Library.SetProbe.Take

/-! Taking a structural match recycles its index and preserves
    the allocation identity of every surviving key. -/
namespace Vive.Core.Reference.Library.OwnerSet.Request
open WordSet (pred encode vacant)
variable (r : Request)

def pos (r : Request) := pred r.probe.root r.probe.cut.before
def erase (r : Request) : Table := WordSet.erase r.table r.selected

theorem position : r.pos=WordSet.point r.table r.selected := by
  unfold pos WordSet.point WordSet.home
  rw [r.cut,r.home];rfl

theorem remaining (x : OwnerKey.Key) :
    x∈r.erase.items ↔ x∈r.table.items ∧ ¬x.same r.key := by
  unfold erase
  rw [WordSet.erased_members r.valid.full]
  by_cases live : x∈r.table.items
  · rw [r.valid.selected_iff live];rfl
  · simp [live]

theorem erased : r.erase.Valid :=
  ⟨WordSet.erased r.valid.full _,fun a b =>
    r.valid.distinct ((r.remaining _).mp a).1 ((r.remaining _).mp b).1⟩

theorem missing : r.erase.lookup r.key=none := List.find?_eq_none.mpr fun _ h => ((r.remaining _).mp h).2
theorem keeps (miss : r.index=none) : r.erase=r.table := WordSet.keep _ (r.aligned.symm.trans miss)

def physical (i : Nat) (hit : r.index=some i) : SetProbe.Take.Input OwnerKey.Key :=
  let h := r.aligned.symm.trans hit
  { row := r.table.row, dir := r.table.dir, top := r.table.top, pos := r.pos, idx := i, value := r.get i
    fits := r.valid.full.fits, pred := r.position.symm ▸ WordSet.inside r.valid.full h
    inside := WordSet.occupied r.valid.full h, width := rfl
    item := r.valid.full.cell (WordSet.hit_ _ _ _ h).1
    policy := r.policy, mem := r.mem }

theorem restored (hit : r.index=some i) : (r.physical i hit).after=r.erase.owner := by
  have h := r.aligned.symm.trans hit
  unfold erase WordSet.Table.owner WordSet.Table.links
  rw [WordSet.top_erase,WordSet.cap_erase,WordSet.returned r.valid.full h,WordSet.directory r.valid.full h,
    WordSet.Directory.free,WordSet.threaded,←r.position]
  simp only [WordSet.Directory.set,WordSet.same]
  rfl
end Vive.Core.Reference.Library.OwnerSet.Request
