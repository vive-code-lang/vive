-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.State
import ViveProofs.Libraries.IndexedSort.Model.Sequence

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference IndexedSort

abbrev Storage := Array Value

def contents (xs : Storage) (i : Nat) := xs[i]?.getD default

/-- Selected contiguous elements in a dense initialized buffer. Indices
    inside the window are relative to its first resident. -/
structure Window where
  initial : Storage
  cap : Nat
  first : UInt64
  count : UInt64
  policy : Value
  inside : first.toNat + count.toNat ≤ initial.size
  addressable : first.toNat + count.toNat ≤ UInt64.size
  allowed : Value → Prop
  order : Order Value
  mayRefuse : Prop

namespace Window
variable (w : Window)

abbrev start := w.first.toNat
abbrev n := w.count.toNat
def stop := w.start + w.n
abbrev root (xs : Storage) : Option Value := some (.buffer w.cap xs)
abbrev policyRef : Option Value := some (.reference w.policy)
abbrev slice (xs : Storage) : Option Value := some (.slice xs w.start w.stop)
def read (xs : Storage) := shift (contents xs) w.start

/-- During an algorithm a permutation preserves each element’s
    comparator domain and never touches the preceding prefix. -/
structure Valid (xs : Storage) : Prop where
  size : xs.size = w.initial.size
  before : Before (contents w.initial) (contents xs) w.start
  members : ∀ i, i < w.n → w.allowed (w.read xs i)

theorem valid (args : ∀ i, i < w.n → w.allowed (w.read w.initial i)) : w.Valid w.initial :=
  ⟨rfl,fun _ _ => rfl,args⟩

theorem sized : w.n < UInt64.size := w.count.toNat_lt

theorem index (bound : i < w.n) : (w.first + i.toUInt64).toNat = w.start+i := by
  have lim := w.addressable
  have fits : w.start+i < UInt64.size := by change i < w.count.toNat at bound; unfold start; omega
  have lower := Nat.lt_trans bound w.sized
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat_of_lt' lower]
  exact Nat.mod_eq_of_lt fits

variable {w}

theorem Valid.fits (valid : w.Valid xs) : w.stop ≤ xs.size := valid.size.symm ▸ w.inside

theorem Valid.holds (valid : w.Valid xs) (low : i < w.n) : w.start+i < xs.size :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left low _) valid.fits

theorem load (valid : w.Valid xs) (low : i < w.n) : (xs.toSubarray w.start w.stop)[i]? = some (w.read xs i) := by
  have stop := valid.fits
  have begin_ : w.start ≤ w.stop := Nat.le_add_right ..
  have in_ : i < (xs.toSubarray w.start w.stop).size := by
    simp only [Array.toSubarray,stop,begin_,↓reduceDIte,Subarray.size]
    unfold Window.stop
    omega
  have hit : i+w.start < xs.size := by rw [Nat.add_comm]; exact valid.holds low
  rw [getElem?_pos _ i in_]
  change some ((xs.toSubarray w.start w.stop).get ⟨i,in_⟩) = _
  simp [Subarray.get,Array.toSubarray,stop,begin_,read,contents,shift,Nat.add_comm,hit]

/-- A permutation in the window maps to exchanges of whole original
    residents with the same exterior on both sides of the window. -/
theorem whole (valid : w.Valid xs) (edits : Moves w.n (w.read w.initial) (w.read xs)) :
    Edits w.start w.stop (contents w.initial) (contents xs) := by
  unfold Window.stop
  rw [Nat.add_comm]
  exact Edits.lift edits valid.before

end Window

end ViveProofs.Libraries.Resident
