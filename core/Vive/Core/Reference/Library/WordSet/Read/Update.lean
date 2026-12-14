-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Slots
import Vive.Core.Reference.Library.SetProbe.Take

/-! A successful lookup supplies the predecessor and occupied
    position required to transfer the resident and recycle its slot. -/
namespace Vive.Core.Reference.Library.WordSet.Read
open Adapter

private def removed (x : Input true) : SetProbe.Take.Input UInt64 where
  row := x.val.t.row
  dir := x.val.t.dir
  top := x.val.t.top
  pos := x.val.position
  idx := idx x.val
  value := x.val.key
  fits := x.val.valid.fits
  pred := inside x.val.valid (found_ x)
  inside := occupied x.val.valid (found_ x)
  width := rfl
  item := by
    change x.val.t.slots[idx x.val]?.join=_
    rw [hit x.val.valid (found_ x)];rfl
  policy := x.val.policy
  mem := x.val.mem

private def takeFrame (done : Bool) : Frame :=
  #[(owner done).symbol,reg .ptr,reg .idx,opts done (reg .key)]

def take? (p : Checked) (b : Bool) : Summarize (world b) p := match b with
  | false => fun _ _ _ => none
  | true => fun q f m => do
    if h : f=takeFrame false ∧ m=0 then
      let c ← SetProbe.Take.certify? UInt64 p q
      return ⟨true,takeFrame true,0,⟨c.cost.fixed,0⟩,false,fun x => by
        have run_ := c.executes (removed x)
        have price : (Cost.mk c.cost.fixed 0).bound (world true x).units=c.cost.bound 0 := by simp [Cost.bound]
        dsimp only;rw [h.1,h.2,price];exact run_,by intro h;contradiction⟩
    none

end Vive.Core.Reference.Library.WordSet.Read
