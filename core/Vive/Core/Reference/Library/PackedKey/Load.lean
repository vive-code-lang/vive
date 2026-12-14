-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.State
import Vive.Core.Reference.Library.OwnerKey.Fold

namespace Vive.Core.Reference.Library.PackedKey
open Adapter

theorem loadPacket (e : Env W V) {f : Template W V} (k : OwnerKey.Key)
    (src : f.object? owner=some v) (ref_ : e.object v=.reference k.owner)
    (idx : f.number? arg=some (.ref pos)) (address : e.scalar pos=i.toUInt64)
    (inside : i<k.cells.size) (data : e.scalar value=k.cells[i]!) :
    runOp policy (e.slots f) mem (.load dst owner arg)=
      .ok ⟨true,e.slots (f.set! dst (.word (.ref value))),mem⟩ := by
  have cells : readWords (e.slots f) owner=.ok k.cells.toSubarray := by
    unfold readWords;rw [e.held src,ref_];rfl
  have ptr : readArg (e.slots f) arg=.ok i.toUInt64 := by
    rw [←address];exact e.arg idx
  have found : k.cells[i]?=some (e.scalar value) := by
    rw [data,getElem!_def,getElem?_pos k.cells i inside]
  rw [OwnerKey.loadCell cells ptr (Nat.lt_trans inside k.fits),found,Env.put];rfl

end Vive.Core.Reference.Library.PackedKey
