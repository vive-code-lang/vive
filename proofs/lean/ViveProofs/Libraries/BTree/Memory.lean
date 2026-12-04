-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Arena

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

open Resident (dropRef)

theorem Arena.load {s : Bank} (v : Arena) (site : q.code[pc]? = some (.step (.load dst src index) yes no))
    (pos : i < v.nodes.size) (val : v.cell i = j)
    (held : readWords (packed n s) src = .ok v.nodes.table.toSubarray)
    (read : readArg (packed n s) index = .ok i.toUInt64)
    (more : At p pol q n yes m (s.set dst (reg j)) P) : At p pol q n pc m s P := by
  subst j
  refine At.write site dst _ ?_ more
  rw [Resident.Stable.loadTable held read pos (Nat.lt_trans pos v.words),Keys.packed_set]

theorem Arena.eof (v : Arena) (site : q.code[pc]? = some (.step (.load dst src index) yes no))
    (nil_ : v.nodes.size = 0) (held : readWords (packed n s) src = .ok v.nodes.table.toSubarray)
    (read : readArg (packed n s) index = .ok k)
    (more : At p pol q n no m s P) : At p pol q n pc m s P := by
  have size : v.nodes.table.toSubarray.size = 0 := by
    change v.nodes.table.size = 0 at nil_
    simp [Array.toSubarray,Subarray.size,nil_]
  have empty : v.nodes.table.toSubarray[k.toNat]? = none := getElem?_neg _ _ (by rw [size]; omega)
  refine At.advance site (ok:=false) ?_ more
  simp [runOp,held,read,empty,bind,pure,Except.bind,Except.pure]

theorem Store.borrow {n : Nat} {s : Bank} (v : Store) (site : q.code[pc]? = some (.step (.borrowCell dst src index) y z)) (a : i < v.n)
    (held : liveAt (packed n s) src = .ok (.reference v.entries) ∨ liveAt (packed n s) src = .ok v.entries)
    (read : readArg (packed n s) index = .ok (v.slot i).toUInt64)
    (more : At p pol q n y m (s.set dst (ref (v.pair i))) P) : At p pol q n pc m s P := by
  refine At.advance site (ok:=true) ?_ more
  rcases held with h|h <;>
    simp [runOp,read,h,Store.entries,v.resident i a,UInt64.toNat_ofNat_of_lt' (v.slot_fit a),
      bind,pure,Except.bind,Except.pure,ref,Keys.packed_set,-Array.set!_eq_setIfInBounds,Store.pair]

theorem testZero (site : q.code[pc]? = some (.step (.cmp .eq x (.lit 0)) y z)) (fits : i < UInt64.size)
    (read : readArg (packed n s) x = .ok i.toUInt64)
    (yes : i = 0 → At p pol q n y m s P) (no : i ≠ 0 → At p pol q n z m s P) : At p pol q n pc m s P :=
  Resident.testEq site read rfl fits (show 0 < UInt64.size by decide) yes no

def binding (v : Store) (i : Option Nat) : Option Value := i.map fun k => Value.reference (v.pair k)

end ViveProofs.Libraries.BTree
