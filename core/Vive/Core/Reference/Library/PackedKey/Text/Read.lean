-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Text.Model

namespace Vive.Core.Reference.Library.PackedKey.Text
open Adapter

private theorem writeOut (x : Input (some b)) : x.val.out=(env (some b) x).slots (out b) := by
  unfold Put.Request.out;rw [writes x]
  cases b
  · rw [Put.Request.result,writes x];rfl
  · rfl

variable [DecidableEq Instr]

private def put? (p : Checked) (s : Option Bool) : Summarize (env s) p := match s with
  | none => fun _ _ _ => none
  | some b => fun q f m => do
    if before : f=args ∧ m=0 then
      let c ← Put.certify? p q
      return ⟨b,out b,1,c.cost,false,fun x => by
        have run := c.executes x.val
        simp only [Call.runs,Put.Request.spec,writes x,writeOut x] at run
        rw [before.1,before.2]
        exact run.extend (c.cost.mono (Nat.le_add_left ..)),by intro no;contradiction⟩
    none

private def workers (p : Checked) (s : Option Bool) : Summarize (env s) p := fun q f m => do
  if before : f=validate ∧ m=0 then
    let c ← UTF8.Raw.raw? p q
    return ⟨s.isSome,verdict s.isSome,0,c.cost,false,fun x => by
      have run := c.executes x.val.r
      simp only [Call.runs,UTF8.spec,show UTF8.validated x.val.r.answer=s.isSome from checks x,result x] at run
      rw [before.1,before.2]
      exact run.extend (c.cost.mono (Nat.le_add_right ..)),by intro no;contradiction⟩
  put? p s q f m

def paths (p : Checked) : Cases spec (Option Bool) Bool Obj p :=
  ⟨[none,some false,some true],by intro b;cases b <;>simp,stage,env,pattern,meaning,fun s => {worker:=workers p s}⟩
def certify? (p : Checked) (proc : CheckedProc) := (paths p).certify? proc
end Vive.Core.Reference.Library.PackedKey.Text
