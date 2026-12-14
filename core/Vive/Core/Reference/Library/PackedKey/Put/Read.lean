-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Put.State
import Vive.Core.Reference.Library.PackedKey.From.Read
import Vive.Core.Reference.Library.PackedKey.Equal

namespace Vive.Core.Reference.Library.PackedKey.Put
open Adapter
variable [DecidableEq Instr]

private def write (p : Checked) (k : Phase) : Summarize (env k) p := match k with
  | none => fun _ _ _ => none
  | some b => fun q f m => do
    if h : f=writing false ∧ m=1 then
      let c ← (WordMap.Write.paths (K:=Key) p .upsert).project? layout q
      return ⟨b,writing b,2,c.cost,false,fun x => by
        have run := c.executes x.val.write
        change (putCall x.val.write).runs p q (c.cost.bound (putCall x.val.write).units) at run
        rw [writeCall x] at run
        rw [h.1,h.2]
        exact Returns.extend run (c.cost.mono (Nat.le_add_left ..)),by intro no;contradiction⟩
    none

private def worker (p : Checked) (s : Phase) : Summarize (env s) p := fun q f m => do
  if h : f=packing false ∧ m=0 then
    let c ← From.certify? p q
    return ⟨s.isSome,packing s.isSome,1,c.cost,false,fun x => by
      have run := c.executes x.val.pack
      rw [copyCall x] at run
      rw [h.1,h.2]
      exact Returns.extend run (c.cost.mono (Nat.le_add_right ..)),by intro no;contradiction⟩
  write p s q f m

private def reader (p : Checked) (s : Phase) : Reader (env s) p where
  worker := worker p s
  primitive op f m := match op with
    | .len dst i =>
      if h : f.object? i=some .bytes then
        some ⟨true,f.set! dst len,m,fun x => by
          have live : liveAt ((env s x).slots f) i=.ok (.byteView x.val.r.view) := (env s x).held h
          simp only [runOp,readLength,live,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
      else none
    | .drop i =>
      if h : f.object? i=some .key ∧ m=2 then
        some ⟨true,f.set! i .vacant,3,fun x => by
          simp only [runOp,(env s x).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
      else none
    | _ => none

def paths (p : Checked) : Cases Request.spec Phase Unit Obj p :=
  ⟨[none,some false,some true],by intro b;cases b <;>simp,which,env,pattern,meaning,reader p⟩
def certify? (p : Checked) (proc : CheckedProc) := (paths p).certify? proc
end Vive.Core.Reference.Library.PackedKey.Put
