-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Forward

/-! Pass through the silent operations before the next public
    action. If a native request lies beyond a primitive action,
    the action must have completed on the physical path. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open Interactions (Body)
open ViveProofs.Ownership.Divergence (config)
variable {p : Body} {ctx : Session g σ} {w : Watcher σ} {a : Paths.Location σ}
  {o : Provider.Oracle σ}

theorem advance (path : Approach policy q mem j t pc s)
    (run : Until g policy o w n ⟨⟨q,pc,s⟩,[],mem,h⟩) :
    ∃ k, k ≤ n ∧ Until g policy o w k ⟨⟨q,j,t⟩,[],mem,h⟩ := by
  induction path generalizing n with
  | here => exact ⟨n,Nat.le_refl _,run⟩
  | @jump pc next slots fetch _ ih =>
    have move : Machine.advance g policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,next,slots⟩ [] mem) := by
      simp [Machine.advance,fetch,pure,Except.pure]
    obtain ⟨_,lt,after_⟩ := run.advance move
    obtain ⟨k,le,end_⟩ := ih after_
    exact ⟨k,by omega,end_⟩
  | op fetch ran _ same _ ih =>
    have move := Marked.stepOp (p := g) (stack := []) fetch ran
    rw [same] at move
    obtain ⟨_,lt,after_⟩ := run.advance move
    obtain ⟨k,le,end_⟩ := ih after_
    exact ⟨k,by omega,end_⟩

def Later (p : Body) (ctx : Session g σ) (w : Watcher σ) (n : Nat) (a : Paths.Location σ) :=
  ∃ label b, Paths.Action ctx a label b ∧ label.visible p ∧
    ∃ k, k < n ∧ Until g ctx.policy ctx.oracle w k (config b [])

theorem applies (fetch : a.proc.code[a.pc]? = some (.step op y z))
    (ran : runOp ctx.policy a.slots a.mem op = .ok e) (single : Marked.effects a.proc op a.slots e = [r])
    (want : Until g ctx.policy ctx.oracle w n (config a [])) : Later p ctx w n a := by
  obtain ⟨k,lt,seen⟩ := want.advance (Marked.stepOp fetch ran)
  exact ⟨_,_,.op fetch ran single,rfl,k,lt,seen⟩

theorem performed (fetch : a.proc.code[a.pc]? = some (.step op y z)) (valid : ViveProofs.Ownership.Divergence.comparison op)
    (run : Until g policy o w n (config a [])) : ∃ out, runOp policy a.slots a.mem op = .ok out := by
  have quiet : ¬At g w (config a []) := by
    rintro ⟨_,_,_,_,_,_,_,_,site,_⟩
    cases Option.some.inj (fetch.symm.trans site)
    contradiction
  obtain ⟨_,_,_,step,_⟩ := run.next quiet
  exact ViveProofs.Ownership.Divergence.performed fetch valid step

end Requests

end ViveProofs.Expressions.Resources
