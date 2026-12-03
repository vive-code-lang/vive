-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Table
import ViveProofs.Libraries.Resident.Stable.Model.Region

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

structure Indices where
  id_ : Nat
  table : Table

namespace Indices

abbrev size (a : Indices) := a.table.size
abbrev map (a : Indices) := index a.table
abbrev slot (a : Indices) : Option Value := some (.owner a.id_ a.table)
def write (a : Indices) (i val : Nat) : Indices := { a with table := put a.table i val }

@[simp] theorem size_write : (write a i val).size = a.size := size_put ..

theorem at_write (a : Indices) (low : i < a.size) (fit : v < UInt64.size) : (a.write i v).map i = v := by
  simp [map,index,write,at_put low,UInt64.toNat_ofNat_of_lt' fit]

theorem kept (a : Indices) (diff : i ≠ j) : (a.write i v).map j = a.map j := by
  simp [map,index,write,outside_put diff]

theorem sized (a : Indices) (i : Nat) : a.map i < UInt64.size := UInt64.toNat_lt _

structure Same (a b : Indices) : Prop where
  id_ : b.id_ = a.id_
  size : b.size = a.size

theorem Same.refl (a : Indices) : Same a a := ⟨rfl,rfl⟩
theorem Same.trans (h : Same a b) (next : Same b c) : Same a c := ⟨next.id_.trans h.id_,next.size.trans h.size⟩

structure Changed (lo hi : Nat) (a b : Indices) extends Same a b where
  outside : ∀ j, ¬In lo hi j → b.map j = a.map j

theorem Changed.refl : Changed lo hi a a := ⟨.refl _,fun _ _ => rfl⟩

theorem Changed.write (here : In lo hi i) : Changed lo hi a (a.write i v) :=
  ⟨⟨rfl,size_write⟩,fun _ other => a.kept fun e => other (e ▸ here)⟩

theorem Changed.trans (h : Changed lo hi a b) (next : Changed lo hi b c) : Changed lo hi a c :=
  ⟨h.toSame.trans next.toSame,fun i off => (next.outside i off).trans (h.outside i off)⟩

theorem Changed.extend (h : Changed lo hi a b) (min_ : low ≤ lo) (max_ : hi ≤ high) : Changed low high a b :=
  ⟨h.toSame,fun i no => h.outside i fun yes => no (by unfold In at *; omega)⟩

theorem Changed.before (h : Changed lo hi a b) (r : Run ord a.map first lo) : Run ord b.map first lo :=
  r.congr fun i hit => h.outside i (by unfold In at *; omega)

theorem load (site : q.code[pc]? = some (.step (.load dst owner pos) y z))
    (xs : Indices) (source : liveAt (packed n s) owner = .ok (.owner xs.id_ xs.table))
    (read : readArg (packed n s) pos = .ok i.toUInt64) (low : i < xs.size) (fit : i < UInt64.size)
    (next : At p pol q n y m (Bank.set s dst (reg (xs.map i))) P) : At p pol q n pc m s P := by
  refine At.write site dst _ ?_ next
  rw [loadIndex source read low fit,Keys.packed_set]

theorem store (site : q.code[pc]? = some (.step (.store owner pos item) y z))
    (xs : Indices) (source : liveAt (packed n s) owner = .ok (.owner xs.id_ xs.table))
    (read : readArg (packed n s) pos = .ok i.toUInt64) (val : readArg (packed n s) item = .ok j.toUInt64)
    (low : i < xs.size) (fit : i < UInt64.size)
    (next : At p pol q n y m (Bank.set s owner (xs.write i j).slot) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  rw [storeIndex source read val low fit,Keys.packed_set]
  rfl

end Indices

end ViveProofs.Libraries.Resident.Stable
