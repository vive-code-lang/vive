-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.Find
import Vive.Core.Reference.Library.PackedKey.Set.Action

namespace Vive.Core.Reference.Library.PackedKey.Member
open Adapter WordSet.Read

private def taking (b : Bool) : WordSet.Read.Frame :=
  #[(owner b).symbol,reg .ptr,reg .idx,opts b (held false)]

private def worker [DecidableEq Instr] (p : Checked) (b : Bool) :
    Summarize (world b) p := fun q f m => do
  if initial : m=0 then
    if before : f=probe false then
      let c ← PackedKey.Set.find? p q
      return ⟨b,probe b,0,c.cost,false,fun x => by
        have run := c.executes x.val
        unfold Call.runs PackedKey.Set.Request.spec at run
        rw [lookup x] at run
        rw [before,initial]
        exact run,by intro no;contradiction⟩
    if hit : b=true ∧ f=taking false then
      let reader : Reader (WordSet.Read.world Key true) p := {worker := take? p true}
      let c ← reader.check q (taking false) (taking true) true
      return ⟨true,taking true,0,c.cost,false,fun x => by
        obtain ⟨rfl,rfl⟩ := hit
        rw [initial]
        exact (c.executes (sample x)).extend (c.cost.mono (Nat.le_add_left ..)),by intro no;contradiction⟩
  none

private def reader [DecidableEq Instr] (p : Checked) (b : Bool) : Reader (world b) p where
  worker := worker p b
  primitive op f m := match op with
    | .drop j =>
      if h : f.object? j=some (.atom .resident) ∧ m=0 then
        some ⟨true,f.set! j .vacant,2,fun x => by
          simp only [runOp,(world b x).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
      else structured? (env b) (.drop j) f m
    | op => structured? (env b) op f m

def paths [DecidableEq Instr] (k : Kind) (p : Checked) : Cases (spec k) Bool Mark Part p :=
  ⟨[false,true],by decide,has,world,pattern k,meaning k,reader p⟩
def certify? [DecidableEq Instr] (k : Kind) (p : Checked) (proc : CheckedProc) := (paths k p).certify? proc
end Vive.Core.Reference.Library.PackedKey.Member
