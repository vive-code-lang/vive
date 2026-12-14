-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Store.State
import Vive.Core.Reference.Library.BytePool.Index.Intern.Read
import Vive.Core.Reference.Library.BytePool.Replace.Read

namespace Vive.Core.Reference.Library.BytePool.Store
open Machine Adapter

private def unused (hit : Bool) : Part := .tuple (if hit then [.word (.lit 1),.atom .value] else [.word (.lit 0)])
private def intern (cached : Bool) (s : Phase) : Pattern Bool Part :=
  let original := (state .pool cached .index .rows (atom .value) .vacant).push .vacant
  let result := if s.isSome then (state .pool cached .next .changed .vacant ord).push (.object (unused (s.getD false)))
    else (state .pool cached .next .changed (atom .value) .vacant).push .vacant
  ⟨original,s.isSome,result,1⟩

private theorem internal (cached : Bool) (s : Phase) (a : State s) :
    (intern cached s).eval (world cached s a)=a.val.spec cached := by
  unfold Index.Intern.Input.spec Index.Intern.Input.spare
  rw [takes a,hit a];cases s
  · cases cached <;>rfl
  · rename_i b;cases b <;>cases cached <;>rfl

private def worker? [DecidableEq Instr] (cached : Bool) (s : Phase) (p : Checked) :
    Summarize (world cached s) p := fun q f m =>
  let publish := Collection.Delegate.service 0 (intern cached s) (env:=world cached s)
    Subtype.val (fun _=>Nat.le_refl _) (fun a=>by rw [←internal cached s a];rfl) (Index.Intern.certify? cached p)
  publish q f m <|> if yes : s.getD false then
    Collection.Delegate.service 1 ⟨#[atom .changed,ord,atom .value],true,#[atom .edited,ord,.vacant],2⟩
      (env:=world cached s) (fun a=>swap a.val)
      (fun a=>by unfold Replace.Input.spec;split <;>exact Nat.zero_le _)
      (fun a=>by unfold Replace.Input.spec;rw [if_pos (selected a.val ((hit a).trans yes))];rfl)
      (Replace.certify? p) q f m
  else none

private theorem discard (a : State s) (b : Bool) :
    release ((world cached s a).object (unused b)) ((world cached s a).memory 1) =
      (world cached s a).memory (if b then 3 else 1) := by
  cases b
  · change release (.record [.word 0]) a.val.memory=a.val.memory
    simp [release]
  · change release (.record [.word 1,a.val.value]) a.val.memory=release a.val.value a.val.memory
    simp [release]

private def primitive (cached : Bool) (s : Phase) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world cached s) op f m) :=
  match op with
  | .drop i =>
    if h : f.object? i=some (unused (s.getD false)) ∧ m=1 then
      some ⟨true,f.set! i .vacant,if s.getD false then 3 else 1,fun a => by
        have held := (world cached s a).held h.1
        dsimp only; simp only [runOp,held,h.2,Env.put,Env.value,bind,Except.bind,pure,Except.pure]
        rw [discard]⟩
    else structured? (env cached s) (.drop i) f m
  | op => structured? (env cached s) op f m

def paths [DecidableEq Instr] (k : Kind) (cached : Bool) (p : Checked) : Cases (spec k cached) Phase Bool Part p :=
  ⟨[none,some false,some true],by intro v;cases v <;>simp,which,world cached,pattern k cached,meaning k cached,
   fun s=>{worker:=worker? cached s p,primitive:=primitive cached s}⟩

def certify? [DecidableEq Instr] (k : Kind) (cached : Bool) (p : Checked) (q : CheckedProc) :=
  (paths k cached p).certify? q

end Vive.Core.Reference.Library.BytePool.Store
