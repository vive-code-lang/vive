-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Producer.Opening
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reserve

/-! An opening releases a truncated suffix in order or asks for
    geometric growth before accepting a single producer value. -/
namespace Vive.Core.Reference.Library.Collection.Producer.Dense
open BufferRepeat Compaction
abbrev Request := Resize.Request false
variable (r : Request)

def initial := Value.buffer r.cap r.live
def units := r.live.size-r.stop.toNat
def quota := (Resize.added r).toUInt64

def prepare : Prepared :=
  if r.stop.toNat < r.live.size then
    ⟨true,.buffer r.cap (Truncate.kept r.live r.stop),0,Truncate.discard r.mem (r.live.toList.drop r.stop.toNat)⟩
  else
    let (ok,m) := Resize.ticket false r
    ⟨ok,.buffer (if ok then Resize.capacity false r else r.cap) r.live,quota r,m⟩
def opening : Opening := ⟨initial r,r.value,r.stop,r.policy,r.mem,units r,prepare r⟩
abbrev before := (opening r).before
abbrev pending := (opening r).pending
def spec : Bool → Request → Adapter.Call := Opening.spec opening

theorem same (e : r.stop.toNat = r.live.size) :
    prepare r = ⟨true,initial r,0,r.mem⟩ := by
  have unchanged : Resize.capacity false r = r.cap := if_pos (e ▸ r.valid)
  simp [prepare,e,Resize.ticket,unchanged,Reference.request,initial,quota,Resize.added]

theorem fits : r.live.size < 2^64 := Nat.lt_of_le_of_lt r.valid r.fit
end Vive.Core.Reference.Library.Collection.Producer.Dense
