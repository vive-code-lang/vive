-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Erase.Model

namespace Vive.Core.Reference.Library.PackedKey.Erase
open Adapter WordMap.Remove
private abbrev Slot := WordMap.Remove.Slot
private def policy : Slot := .object (.ref (.tuple []))
private def hash (val : Slot) := #[policy,bytes,val]
private def position (pos : Slot) := #[map false,policy,bytes,reg .hash,pos]
private def taking := #[map false,reg .pos,Symbol.vacant,Symbol.vacant]
private def taken := #[map true,reg .next,.object (.atom .key),.object (.atom .value)]

private theorem positioned (x : Input b) :
    (world b x).slots (position (reg .pos)) = x.val.result .position x.val.search.cursor x.val.answer := by
  rw [cursor];rfl

private def worker? [DecidableEq Instr] (b : Bool) (p : Checked) :
    Summarize (world b) p := fun code f m => do
  if m0 : m=0 then
    if before : f=hash .vacant then
      let c ← Policy.hash? p code
      return ⟨true,hash (reg .hash),m,c.cost,false,fun x => by
        unfold entry
        rw [before,m0]
        exact Returns.extend (c.executes x.val.r) (c.cost.mono (Nat.le_trans x.val.fits (Nat.le_max_left ..))),by intro no;contradiction⟩
    if before : f=position .vacant then
      let c ← Probe.certify? .position p code
      return ⟨b,position (reg .pos),m,c.cost,false,fun x => by
        unfold entry
        dsimp only
        rw [before,m0,positioned]
        have e := c.executes x.val
        change Returns p x.val.r.policy (c.cost.bound x.val.work) (Machine.frame code (x.val.args .position))
          x.val.r.mem x.val.answer.isSome (x.val.result .position x.val.search.cursor x.val.answer) x.val.r.mem at e
        rw [lookup x] at e
        exact e.extend (c.cost.mono (Nat.le_max_left ..)),by intro no;contradiction⟩
    if yes : b=true ∧ f=taking then
      let c ← (WordMap.Remove.reader (K:=Key) p false true).check code taking taken true
      return ⟨true,taken,m,c.cost,false,fun x => by
        obtain ⟨rfl,rfl⟩ := yes
        rw [m0]
        exact c.executes (sample x),by intro no;contradiction⟩
  none

private def primitive (b : Bool) (op : Op) (f : WordMap.Remove.Frame) (m : Nat) :
    Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .drop j =>
    if h : f.object? j=some (.atom .key) ∧ m=0 then
      some ⟨true,f.set! j .vacant,1,fun x => by
        simp only [runOp,(world b x).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else structured? (env b) (.drop j) f m
  | op => structured? (env b) op f m

def paths [DecidableEq Instr] (pair : Bool) (p : Checked) : Cases (spec pair) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world,pattern pair,meaning pair,fun b =>
    {worker:=worker? b p,primitive:=primitive b}⟩
def certify? [DecidableEq Instr] (pair : Bool) (p : Checked) (proc : CheckedProc) := (paths pair p).certify? proc

end Vive.Core.Reference.Library.PackedKey.Erase
