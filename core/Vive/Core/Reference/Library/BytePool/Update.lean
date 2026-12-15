-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Replace.Read
import Vive.Core.Reference.Library.Adapter.Counter

namespace Vive.Core.Reference.Library.BytePool.Update
open Adapter
open Replace (Site Mark Data Part Frame atom)

structure Input extends Request where
  before : UInt64
  delta : UInt64
  payload : ∀ e, toRequest.row=some e → e.payload=Counter.record before
  fits : pool.entries.size<UInt64.size

namespace Input
variable (x : Input)
def change : Counter.Input := ⟨x.before,x.delta,0,x.mem,x.policy⟩
def swap : Replace.Input := ⟨x.toRequest,Counter.record x.change.after,x.fits⟩
def args (rows : Pool) := #[some (.record [x.index,rows.record]),word x.id,word x.delta]
def spec : Call :=
  ⟨x.args x.pool,x.mem,x.policy,0,x.swap.found && x.change.ok,
   x.args (if x.swap.found then x.swap.result else x.pool),x.mem⟩
end Input

private abbrev Arm := Bool × Bool
private def classify (x : Input) := (x.swap.found,x.change.ok)
private def used {b} (x : Sample classify b) : Site b.1 :=
  ⟨x.val.swap,congrArg Prod.fst x.property,x.val.delta⟩
private abbrev world (b : Arm) := Replace.world b.1 ∘ @used b
private def args (dest : Data) : Frame :=
  #[.object (.tuple [.atom .index,.tuple [.atom .arena,.atom dest]]),.word (.ref .id),.word (.ref .delta)]
private def pattern (b : Arm) : Pattern Mark Part :=
  ⟨args .rows,b.1 && b.2,args (if b.1 then .updated else .rows),0⟩

private theorem meaning (b : Arm) (x : Sample classify b) : (pattern b).eval (world b x)=x.val.spec := by
  have hit : x.val.swap.found=b.1 := congrArg Prod.fst x.property
  have ok : x.val.change.ok=b.2 := congrArg Prod.snd x.property
  unfold Input.spec; rw [hit,ok];rcases b with ⟨_ | _,z⟩ <;>rfl

private def callback (ok : Bool) : Pattern Mark Part :=
  ⟨#[atom .payload,.word (.ref .delta)],ok,#[atom .proposal,.word (.ref .delta)],0⟩

private theorem bound (hit : b.1=true) (x : Sample classify b) :
    (callback b.2).eval (world b x)=x.val.change.spec false := by
  have found := x.val.swap.hit ((used x).property.trans hit)
  have count := x.val.payload _ found
  have ok : x.val.change.ok=b.2 := congrArg Prod.snd x.property
  change Call.mk #[some x.val.swap.old.payload,word x.val.delta] _ _ _ _ _ _=_
  unfold Counter.Input.spec; rw [count,ok];rfl

private def reader (p : Checked) (b : Arm) : Reader (world b) p :=
  let local_ := (Replace.reader p b.1).specialize (@used b)
  if hit : b.1 then
    {local_ with worker:=(callback b.2).worker (·.val.change) (bound hit) (Counter.certify? false p)}
  else local_

private def paths (p : Checked) : Cases Input.spec Arm Mark Part p :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],by rintro ⟨_ | _,_ | _⟩ <;>decide,
   classify,world,pattern,meaning,reader p⟩

def certify? (p : Checked) (q : CheckedProc) := (paths p).certify? q

end Vive.Core.Reference.Library.BytePool.Update
