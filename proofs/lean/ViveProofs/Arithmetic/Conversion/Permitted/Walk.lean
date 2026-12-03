-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Permitted.Step
import ViveProofs.Arithmetic.Conversion.Path

/-!
# Every permitted source return satisfies the recovered numerical tree

The reader follows the source's actual branch at each action and
substitutes the private callee's results when resuming a call.
Every completed execution admitted by the IEEE machine yields the
tree's status and a value allowed by its mathematical expression.
The original memory is preserved. The reference interpretation
also supplies a completed execution at the certificate's fuel.
-/

namespace ViveProofs.Arithmetic.Conversion.Permitted

open Vive.Core Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Floating (Calculates Root Prediction Completion)
variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {p : Checked}
variable {q : CheckedProc} {pc : Nat} {stack : List Machine.Continuation} {policy : RunPolicy}
variable {m final : Memory} {ok : Bool} {out : Slots}

def Satisfies (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (index : Nat) (tree : Tree) (ok : Bool) (out : Slots) :=
  ∃ v, Publishes index v ok out ∧ Outcome vars tree v

theorem follows (path : Walk find index n q pc tbl parked_ tree)
    (lookup : ∀ name child, find name = some child → p.findProc? name = some child)
    (model : Holds vars tbl slots) (pending : Suspended vars (Allows vars) parked_ stack)
    (run : Run p policy ⟨q,pc,slots⟩ stack m ok out final) : final = m ∧ Satisfies vars index tree ok out := by
  induction path generalizing slots stack with
  | ok ret term =>
    cases pending
    obtain ⟨done, mem, _⟩ := (Floating.completion_return ret).mp run
    obtain ⟨rfl,rfl⟩ := Machine.Stop.returned.inj done
    have value := model.value _ _ term
    exact ⟨mem, _, ⟨value.present.symm,fun _ => CallInventory.value_eq_join _ _⟩, value⟩
  | err ret =>
    cases pending
    obtain ⟨done, mem, _⟩ := (Floating.completion_return ret).mp run
    obtain ⟨rfl,rfl⟩ := Machine.Stop.returned.inj done
    exact ⟨mem, none, ⟨rfl,by simp⟩, rfl⟩
  | jump site _ ih =>
    apply ih model pending (after run site rfl ?_)
    simp [Machine.advance,site,pure,Except.pure]
  | clear site _ ih =>
    refine ih (model.clear _) pending (after run site rfl ?_)
    simp [Machine.advance,site,runOp,pure,Except.pure,bind,Except.bind]
  | move site live _ ih =>
    obtain ⟨_, found, value⟩ := model.read live
    refine ih ((model.clear _).install _ value) pending (after run site rfl ?_)
    simp [Machine.advance,site,runOp,found,pure,Except.pure,bind,Except.bind]
  | @call pc name child n tbl xs q y z ks t ts site found local_ _ ih =>
    have prep : prepareCall slots xs [] = .ok (some (FrameOccupancy.Composition.gather slots xs, [])) := rfl
    have got := lookup _ _ found
    have noNative := Option.isNone_iff_eq_none.mp local_
    refine ih (model.child ..) (.cons (pc := pc) (model.move _) pending) (after run site rfl ?_)
    simp only [Machine.advance, site, prep, Machine.findProc, got, noNative,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    rfl
  | return_ site k _ ih =>
    cases pending with
    | cons head tail =>
      refine ih (head.restore model _) tail (after run site rfl ?_)
      simp only [Machine.advance, site, pure, Except.pure]
      rfl
  | always site calc_ sure _ ih =>
    have h := step model site calc_ run
    simp only [Continues, pass, sure, ↓reduceIte] at h
    obtain ⟨_,v,t⟩ := h
    exact ih v pending t
  | cases site calc_ test _ _ iy in_ =>
    have h := step model site calc_ run
    simp only [Continues, pass, test, Satisfies, Outcome, decide_eq_true_eq] at h ⊢
    split at h
    · rename_i yes
      obtain ⟨_,update,rest⟩ := h
      simp only [yes, ↓reduceIte]
      exact iy update pending rest
    · rename_i no
      simp only [no, ↓reduceIte]
      exact in_ model pending h

theorem program (code : Program p q index tree) (valid : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (run : Run p policy (Machine.frame q args) [] m ok out final) :
    final = m ∧ Satisfies (inputs args) index tree ok out :=
  follows code.walk (fun _ _ h => h) (of_model (enter valid)) .nil run

end ViveProofs.Arithmetic.Conversion.Permitted
