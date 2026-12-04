-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Plan
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

abbrev Table := Array UInt64

def index (xs : Table) (i : Nat) := (xs[i]?.getD 0).toNat

def put (xs : Table) (i n : Nat) := xs.set! i n.toUInt64

abbrev normalize (xs : Table) (i : Nat) := put xs i i

@[simp] theorem size_put (xs : Table) (i n : Nat) : (put xs i n).size = xs.size := by simp [put]

theorem at_put (low : i < xs.size) : (put xs i n)[i]? = some n.toUInt64 := by simp [put,low]

theorem outside_put (diff : i ≠ j) : (put xs i n)[j]? = xs[j]? := by simp [put,diff]

theorem reset_index (hit : i < xs.size) (fit : i < UInt64.size) :
    index (normalize xs i) = reset (index xs) i := by
  funext j
  by_cases same : i = j
  · subst j
    simp [index,reset,at_put hit,UInt64.toNat_ofNat_of_lt' fit]
  · simp [index,reset,outside_put same,Ne.symm same]

/-- An index buffer can have additional capacity or elements past
    the active range. Their contents survive plan application. -/
structure Preserved (n : Nat) (start updated : Table) : Prop where
  size : updated.size = start.size
  after : ∀ j, n ≤ j → updated[j]? = start[j]?

theorem Preserved.ok : Preserved n xs xs := ⟨rfl,fun _ _ => rfl⟩

theorem Preserved.step (h : Preserved n xs ys) (i) (lt : k < n) : Preserved n xs (put ys k i) :=
  ⟨(size_put ys k i).trans h.size,fun j low => (outside_put (by omega)).trans (h.after j low)⟩

theorem Preserved.trans (h : Preserved n xs ys) (g : Preserved n ys zs) : Preserved n xs zs :=
  ⟨g.size.trans h.size,fun j low => (g.after j low).trans (h.after j low)⟩

theorem loadTable {xs : Table} (source : readWords s owner = .ok xs.toSubarray) (read : readArg s pos = .ok i.toUInt64)
    (low : i < xs.size) (fit : i < UInt64.size) :
    runOp pol s m (.load dst owner pos) = .ok ⟨true,s.set! dst (reg (index xs i)),m⟩ := by
  have in_ : i < xs.toSubarray.size := by simpa [Array.toSubarray,Subarray.size] using low
  have hit : xs.toSubarray[i]? = some xs[i] := by
    rw [getElem?_pos _ i in_]
    change some (xs.toSubarray.get ⟨i,in_⟩) = _
    simp [Subarray.get,Array.toSubarray]
  have value : (index xs i).toUInt64 = xs[i] := by simp [index,low]
  simp [runOp,source,read,UInt64.toNat_ofNat_of_lt' fit,hit,reg,value,bind,pure,Except.bind,Except.pure]

theorem loadIndex (source : liveAt s owner = .ok (.owner id_ xs)) (read : readArg s pos = .ok i.toUInt64)
    (low : i < xs.size) (fit : i < UInt64.size) :
    runOp pol s m (.load dst owner pos) = .ok ⟨true,s.set! dst (reg (index xs i)),m⟩ :=
  loadTable (by simp [readWords,source,bind,Except.bind,pure,Except.pure]) read low fit

theorem storeIndex (source : liveAt s owner = .ok (.owner id_ xs))
    (read : readArg s pos = .ok i.toUInt64) (val : readArg s item = .ok j.toUInt64)
    (low : i < xs.size) (fit : i < UInt64.size) :
    runOp pol s m (.store owner pos item) = .ok ⟨true,s.set! owner (some (.owner id_ (put xs i j))),m⟩ := by
  simp [runOp,source,read,val,UInt64.toNat_ofNat_of_lt' fit,show ¬i ≥ xs.size by omega,put,bind,pure,Except.bind,Except.pure]

end ViveProofs.Libraries.Resident.Stable
