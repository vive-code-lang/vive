-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Install.Worker
import ViveProofs.Libraries.Resident.KeySort.Planning.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

open Stable (Indices)

def Rows.window (v : Rows) : Window where
  initial := v.data
  cap := v.cap
  first := 0
  count := v.n.toUInt64
  policy := default
  inside := by rw [UInt64.toNat_ofNat_of_lt' v.limit]; simp [Rows.n]
  addressable := by rw [UInt64.toNat_ofNat_of_lt' v.limit]; simpa using Nat.le_of_lt v.limit
  allowed := suitable v.plan
  order := v.order
  mayRefuse := False

theorem Rows.width (v : Rows) : v.window.n = v.n := UInt64.toNat_ofNat_of_lt' v.limit

theorem Rows.read (v : Rows) (ys) : v.window.read ys = contents ys := rfl

theorem Rows.available (v : Rows) : v.window.Valid v.data := by
  apply v.window.valid
  rw [v.width]
  exact v.ready

structure Reordered (v : Rows) (ys : Storage) : Prop where
  size : ys.size = v.data.size
  moves : Moves v.n v.values (contents ys)
  order : Stable.SortedStable v.order v.values (contents ys) v.n

theorem Reordered.same {v : Rows} (sorted : Sorted v.order v.values v.n) : Reordered v v.data :=
  ⟨rfl,.same,id,⟨fun _ h => h,fun _ _ _ _ e => e⟩,fun _ _ => rfl,sorted,fun _ _ lt _ _ => lt⟩

namespace Install

def fields (v : Rows) (ys : Storage) (idx : Indices) := #[some (.buffer v.cap ys),idx.slot,reg v.n]

private theorem form (v : Rows) (ys) (id_ xs) : args v.window ys id_ xs = fields v ys ⟨id_,xs⟩ := by
  unfold args Stable.Apply.args fields
  rw [v.width]; rfl

theorem vector (c : Certificate q) (v : Rows) (a : Indices) (count : v.n ≤ a.size) (rank : Stable.Run v.positions a.map 0 v.n) :
    ∃ ys b, Returns p pol (3+13*v.n) (Machine.frame q (fields v v.data a)) m true (fields v ys b) m ∧
      a.Same b ∧ Reordered v ys := by
  obtain ⟨plan,sorted⟩ := Stable.Run.full rank
  obtain ⟨ys,ts,ran,post⟩ := worker (pol := pol) (p := p) (m := m) (id_ := a.id_) (xs := a.table) (w := v.window) c rfl v.available
    (by rwa [v.width]) (by rwa [v.width])
  have moved := post.moves
  simp only [Rows.read,Rows.width] at moved
  have actual := post.order
  simp only [Rows.read,Rows.width] at actual
  refine ⟨ys,⟨a.id_,ts⟩,?_,⟨rfl,post.preserved.size⟩,post.valid.size,moved,a.map,Stable.Ordered.of_indices plan sorted actual⟩
  simpa only [form,v.width] using ran

end Install

end ViveProofs.Libraries.Resident.KeySort
