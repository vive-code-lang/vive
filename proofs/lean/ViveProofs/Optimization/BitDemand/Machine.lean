-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import ViveProofs.Optimization.BitDemand.Lowered

/-! Execution with selected load payloads. Dispatch, call frames, return restoration and fault cleanup use the Reference machine. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference
open Machine (Frame Continuation Next Stop)
open Vive.Core.BitDemand.Flow (Reads)

def calls : Op → Bool
  | .call .. => true
  | _ => false

def continued (q : CheckedProc) (yes no : Nat) (ks : List Continuation) (e : Effect) : Next :=
  .next ⟨q,if e.ok then yes else no,e.slots⟩ ks e.mem

def advance (pick : Reads) (p : Checked) (policy : RunPolicy) (f : Frame) (ks : List Continuation) (m : Memory) :=
  match f.proc.code[f.pc]? with
  | some (.step op yes no) =>
    if calls op then Machine.advance p policy f ks m
    else (operation (pick f.proc.decl.name f.pc) policy f.slots m op).map (continued f.proc yes no ks)
  | _ => Machine.advance p policy f ks m

theorem direct {f : Frame} (site : f.proc.code[f.pc]? = some (.step op y n)) (ordinary : calls op = false) :
    Machine.advance p policy f ks m = (runOp policy f.slots m op).map (continued f.proc y n ks) := by
  have no : ∀ name types args windows, op ≠ .call name types args windows := by
    rintro _ _ _ _ rfl; cases ordinary
  exact Machine.advance_primitive site no

theorem advance_whole : advance whole p policy f ks m = Machine.advance p policy f ks m := by
  unfold advance
  split
  · rename_i op yes no site
    cases act : calls op
    · rw [direct site act]
      simp [whole]
    · rfl
  · rfl

def exec (pick : Reads) (p : Checked) (policy : RunPolicy) : Nat → Frame → List Continuation → Memory → Result (Stop × Memory)
  | 0,f,ks,m => Machine.exec p policy 0 f ks m
  | n+1,f,ks,m => do
    match ← advance pick p policy f ks m with
    | .stop out final => return (out,final)
    | .next next rest final => exec pick p policy n next rest final

theorem exec_whole (n : Nat) : exec whole p policy n f ks m = Machine.exec p policy n f ks m := by
  induction n generalizing f ks m with
  | zero => rfl
  | succ j ih => rw [exec,Machine.exec,advance_whole]; simp only [ih]; rfl

private theorem unmodified (kept : Vive.Core.BitDemand.Flow.original pick name pc (.step op y n)) :
    operation (pick name pc) policy s m op = runOp policy s m op := by
  have same : ∀ e, publish (pick name pc) op e = e := by
    intro e
    cases dest : loadSite op with
    | none => simp [publish,dest]
    | some pair =>
      obtain ⟨dst,l⟩ := pair
      have eq := kept l (by simp [Vive.Core.BitDemand.Flow.field,dest])
      simp [publish,dest,eq]
  unfold operation
  cases runOp policy s m op <;> simp [Except.map,same]

theorem intact {f : Frame} (site : f.proc.code[f.pc]? = some ins)
    (ok : Vive.Core.BitDemand.Flow.original pick f.proc.decl.name f.pc ins) :
    advance pick p policy f ks m = Machine.advance p policy f ks m := by
  unfold advance
  rw [site]
  cases ins <;> try rfl
  case step op y n =>
    cases c : calls op
    · simp only [c,Bool.false_eq_true,↓reduceIte,unmodified ok]
      exact (direct site c).symm
    · simp [c]

end ViveProofs.Optimization.BitDemand
