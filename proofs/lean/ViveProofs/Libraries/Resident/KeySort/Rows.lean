-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Model
import ViveProofs.Libraries.Resident.Stable.Model.Merge
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

def key (v : Value) := Keys.Field v 0

def suitable (plan : StructuralKeys.Plan) (val : Value) := Keys.Present val 0 ∧ plan.Ready (key val)

structure Rows where
  plan : StructuralKeys.Plan
  cap : Nat
  data : Storage
  sized : data.size < UInt64.size
  ready : ∀ i, i < data.size → suitable plan (contents data i)

namespace Rows

abbrev n (v : Rows) := v.data.size
abbrev values (v : Rows) := contents v.data
abbrev slot (v : Rows) : Option Value := some (.buffer v.cap v.data)
abbrev order (v : Rows) := v.plan.order.on key
abbrev positions (v : Rows) := Stable.original v.order v.values

theorem limit (v : Rows) : v.n < UInt64.size := v.sized

theorem valid (v : Rows) (i) (h : i < v.n) : v.data[i]? = some (v.values i) := by
  have ok : i < v.data.size := h
  simp [values,contents,ok]

theorem borrow {n : Nat} (site : q.code[pc]? = some (.step (.borrowCell dst src idx) y z))
    (v : Rows) (bound : i < v.n) (buf : liveAt (packed n s) src = .ok (.buffer v.cap v.data))
    (read : readArg (packed n s) idx = .ok i.toUInt64)
    (next : At p pol q n y m (Bank.set s dst (ref (v.values i))) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,buf,read,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans bound v.sized),v.valid i bound,
    bind,pure,Except.bind,Except.pure,ref,packed_set,-Array.set!_eq_setIfInBounds]

end Rows

end ViveProofs.Libraries.Resident.KeySort
