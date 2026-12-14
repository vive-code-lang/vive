-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.State
import Vive.Core.Reference.Library.SetProbe.Reader

/-! Read the chain-link worker using the same directory and cell
    evidence as a resident-key probe. -/
namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter
open SetProbe (Phase)

private def input (x : Input k) : SetProbe.Input keys k := ⟨x.val.scan,x.property⟩
private def before (hit : Bool) : SetProbe.Frame :=
  #[SetProbe.ref .cells,SetProbe.ref .meta,SetProbe.reg .ptr,
    if hit then SetProbe.reg .idx else .vacant,if hit then SetProbe.ref .item else .vacant]
private def link (hit : Bool) : Frame :=
  #[ref .cells,ref .meta,reg .ptr,if hit then reg .idx else .vacant,if hit then ref .item else .vacant]
private theorem slots (x : Input k) (b : Bool) :
    (SetProbe.world keys k (input x)).slots (before b)=(world k x).slots (link b) := by
  have row : x.val.scan.r.row=x.val.req.t.row.storage := by rw [x.val.origin];rfl
  have dir : x.val.scan.r.dir=x.val.req.t.dir := by rw [x.val.origin];rfl
  cases b <;>simp only [SetProbe.world,input,World.structured,SetProbe.env,SetProbe.values,world,env,values,
    link,before,Bool.false_eq_true,↓reduceIte,Env.slots,List.map_toArray,List.map_cons,List.map_nil,
    Env.value,SetProbe.reg,SetProbe.ref,reg,ref,Env.number,Env.structured,Payload.value,row,dir]<;>rfl

private def present : Phase → Bool | .visit _ => true | _ => false
def link? (p : Checked) (k : Phase) : Summarize (world k) p := fun q f m => do
  if h : f=link false then
    let c ← (SetProbe.linkReader (K:=keys) p k).check q (before false) (before (present k)) (present k)
    return ⟨present k,link (present k),m,c.cost,false,fun x => by
      have e := c.executes (input x)
      unfold entry at e ⊢
      dsimp only at e ⊢
      rw [slots,slots] at e
      change Returns p x.val.scan.r.policy (c.cost.bound (if k=.enter then 0 else keys.work x.val.scan.r.key))
        _ x.val.scan.r.mem _ _ x.val.scan.r.mem at e
      rw [x.val.origin] at e
      rw [h]
      apply e.extend
      apply c.cost.mono
      split <;> first | exact Nat.zero_le _ | exact Nat.le_refl _,by intro h;contradiction⟩
  none

end Vive.Core.Reference.Library.PackedKey.Set
