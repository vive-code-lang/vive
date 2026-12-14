-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Probe.Read
import Vive.Core.Reference.Library.PackedKey.Borrow.Model

namespace Vive.Core.Reference.Library.PackedKey.Borrow
open Adapter
private def policy : Slot := .object (.ref (.tuple []))
private def digest : Slot := .word (.ref .hash)
private def hash (v : Slot := .vacant) := #[policy,bytes,v]
private def row (at_ emptySlot bucket : Slot := .vacant) :=
  #[.object (.ref (.atom .cells)),.word (.ref .mask),digest,policy,bytes,at_,emptySlot,bucket]
private def result (q : Kind) (b : Bool) :=
  let held := Payload.tuple [.word (.ref .stored),.atom .key,value q]
  row (.word (.ref .cursor)) (.word (.lit (if b then 0 else 1))) (if b then .object (.ref held) else .vacant)

private theorem returns (q : Kind) (b : Bool) (x : Input b) :
    (world q b x).slots (result q b)=(source q x.val).result .borrow x.val.search.cursor x.val.answer := by
  rw [pick x];cases q <;>cases b <;>rfl

private def worker? [DecidableEq Instr] (q : Kind) (b : Bool) (p : Checked) :
    Summarize (world q b) p := fun code f m => do
  if before : f=hash .vacant then
    let c ← Policy.hash? p code
    return ⟨true,hash digest,m,c.cost,false,fun x => by
      unfold entry
      rw [before]
      exact Returns.extend (c.executes x.val.r) (c.cost.mono x.val.fits),by intro no;contradiction⟩
  if before : f=row .vacant then
    let c ← Probe.certify? .borrow p code
    return ⟨b,result q b,m,c.cost,false,fun x => by
      unfold entry
      dsimp only
      rw [before,returns]
      have e := c.executes (source q x.val)
      change Returns p x.val.r.policy (c.cost.bound x.val.work) (Machine.frame code ((source q x.val).args .borrow))
        x.val.r.mem x.val.answer.isSome ((source q x.val).result .borrow x.val.search.cursor x.val.answer) x.val.r.mem at e
      rw [show x.val.answer.isSome=b from x.property] at e
      exact e,by intro no;contradiction⟩
  none

def paths [DecidableEq Instr] (q : Kind) (p : Checked) : Cases (spec q) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world q,pattern q,meaning q,fun b =>
    {worker:=worker? q b p,primitive:=structured? (env q b)}⟩
def certify? [DecidableEq Instr] (q : Kind) (p : Checked) (proc : CheckedProc) := (paths q p).certify? proc

end Vive.Core.Reference.Library.PackedKey.Borrow
