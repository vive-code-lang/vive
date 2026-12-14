-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.TextView.Model
import Vive.Core.Reference.Library.Collection.Reader

namespace Vive.Core.Reference.Library.PackedKey.TextView
open Adapter
private def string_ (b : Bool) : Template Unit Obj :=
  #[.object .text,if b then .object .slice else .vacant]

private def workers [DecidableEq Instr] (p : Checked) (b : Bool) :
    Summarize (env b) p := fun q f m => do
  if h : f=string_ false then
    let c ← UTF8.Views.Plan.data.certify? p q
    return ⟨true,string_ true,m,c.cost,false,fun x => by
      have run := c.executes x.val.text.source
      rw [x.val.text.asBytes] at run
      rw [h]
      exact Returns.extend run (c.cost.mono (Nat.zero_le _)),by intro no;contradiction⟩
  if h : f=row .view false then
    let c ← Borrow.certify? .get p q
    return ⟨b,row .view b,m,c.cost,false,fun x => by
      have run := c.executes x.val.lookup
      rw [byteCall x] at run
      rw [h]
      exact run,by intro no;contradiction⟩
  none

private def reader [DecidableEq Instr] (p : Checked) (b : Bool) : Reader (env b) p where
  worker := workers p b
  primitive op f m := match op with
    | .host (.shareBytes dst src) =>
      if h : f.object? src=some .slice then
        some ⟨true,f.set! dst (.object .view),m,fun x => by
          have got : liveAt ((env b x).slots f) src=.ok x.val.text.slice := (env b x).held h
          simp only [runOp,hostOp,hostResult,got,x.val.text.shared,Env.put,bind,Except.bind,pure,Except.pure]
          rfl⟩
      else none
    | .endLoans loans => some ⟨true,f.clear loans,m,fun x => by simp only [runOp,Env.clear,pure,Except.pure];rfl⟩
    | _ => none

def paths [DecidableEq Instr] (p : Checked) : Cases spec Bool Unit Obj p :=
  ⟨[false,true],by decide,found,env,pattern .text,meaning,reader p⟩
def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) := (paths p).certify? proc
end Vive.Core.Reference.Library.PackedKey.TextView
