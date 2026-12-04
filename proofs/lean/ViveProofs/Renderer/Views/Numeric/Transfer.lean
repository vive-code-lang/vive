-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Transfers
import ViveProofs.Renderer.Views.Numeric.Operands
import ViveProofs.Renderer.Views.Active
import ViveProofs.Renderer.Views.Steps

/-!
Copy and consuming move preserve the complete IEEE encoding, including the sign of zero and every payload bit, in a mixed worker.
-/

namespace ViveProofs.Renderer.Views.Numeric

open Vive Core Reference Native
open IEEE (Precision)
open C.Views (Vars)
open Native.ViewC.Numeric (transport sourceType)
open Native.FloatingC.Flow (transfer)
open Renderer.Floating.Flow (passed previous)
variable {p : Checked} {q : CheckedProc} {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots}
  {prec : Precision} {pc i d : Nat} {take : Bool}

private theorem live (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q start pc s)
    (site : q.code[pc]? = some (.step (transfer take i d) y n)) (kind : sourceType q i = .fp prec) :
    ∃ bits, liveAt s i = .ok (.fp prec bits) := by
  obtain ⟨types,reads⟩ := Typed.local_operands typed here.position.reached site
  have state := here.physical.retire (transfer take i d)
  obtain ⟨v,got,shape⟩ := state.forget.read (i := i) (by
    cases take
    · exact (reads.2.1 (.read,i) List.mem_cons_self).1
    · exact (reads.2.1 (.take,i) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1)
  have ty : (Core.Typing.env p q.decl notes.plan).ty i = .fp prec := by
    simpa [Core.Typing.env,Core.Typing.Env.ty,Core.Typing.Env.slot,sourceType] using kind
  rw [ty] at shape
  cases shape
  exact ⟨_,got⟩

theorem transferred (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q start pc s)
    (site : q.code[pc]? = some (.step (transfer take i d) y n))
    (state : Storage vars.length m s c locs)
    (rule : transport q vars i d prec x z) (run : runOp policy s m (transfer take i d) = .ok eff) :
    Follows (.assign z (.load (.outer x)) (C.label y)) vars m c y n eff locs := by
  obtain ⟨kind,src,dst,width⟩ := rule
  obtain ⟨bits,hit⟩ := live typed here site kind
  have ran : runOp policy s m (transfer take i d) = .ok ⟨true,passed s take i d (.fp prec bits),m⟩ := by
    cases take <;> simp [transfer,runOp,scalarResult,hit,bind,Except.bind,pure,Except.pure,passed,previous]
  cases Except.ok.inj (ran.symm.trans run)
  let word := bits.toNat.toUInt64
  have slot := state.atFP (Workers.live_cell hit)
  have value_ := Group.converted (numberCell src (show C.Views.readWord c i = some word from by simp [C.Views.readWord,slot,word]))
  have fits : C.Views.Fits vars d word := by
    intro narrow
    obtain rfl := width narrow
    change bits.toNat % 2^64 < 2^32
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) bits.isLt
  have put := state.boundedTarget dst fits
  have old : Storage vars.length m (previous s take i) c locs := by
    cases take
    · exact state
    · exact state.clear i
  refine ⟨_,?_,old.updated (number_bound dst) .fp,.assign d word⟩
  simp [C.Views.Block.eval,value_,put,word]

end ViveProofs.Renderer.Views.Numeric
