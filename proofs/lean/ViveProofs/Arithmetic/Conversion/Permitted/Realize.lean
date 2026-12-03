-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Permitted.Walk
import ViveProofs.Arithmetic.Conversion.Permitted.Offer

/-!
# Exact correspondence of numerical trees and source returns

A walk gives a complete execution under each uniform payload
policy. The symbolic tree fixes its control choices from its word
inputs. For a desired terminal result, one of these policies forces
its exact bits even if an intermediate encoding is used repeatedly.
`result_iff` characterizes the entire set of observable source
statuses and result encodings by the mathematical relation. Both
directions retain the original memory.
-/

namespace ViveProofs.Arithmetic.Conversion.Permitted

open Vive.Core Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Floating (Calculates Root Prediction Completion)
variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {p : Checked}
variable {q : CheckedProc} {pc : Nat} {stack : List Machine.Continuation} {policy : RunPolicy}
variable {m final : Memory} {ok : Bool} {out : Slots}

open Arithmetic.Floating (Uniform)
variable {k index : Nat} {tree : Tree}

def CanReturn (k : Nat) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (index : Nat) (tree : Tree)
    (p : Checked) (policy : RunPolicy) (f : Machine.Frame) (stack : List Machine.Continuation) (m : Memory) :=
  ∃ ok out, Run p policy f stack m ok out m ∧ Satisfies (Uniform k) vars index tree ok out

theorem CanReturn.before (h : CanReturn k vars index tree p policy g rest m)
    (step : Machine.Permitted p policy f stack m (.next g rest m)) :
    CanReturn k vars index tree p policy f stack m := by
  obtain ⟨ok,out,run,shape⟩ := h
  exact ⟨ok,out,.next step run,shape⟩

theorem realize (path : Walk find index n q pc tbl parked_ tree)
    (lookup : ∀ name child, find name = some child → p.findProc? name = some child)
    (model : Holds (Uniform k) vars tbl slots) (pending : Suspended vars (Allows (Uniform k) vars) parked_ stack) :
    CanReturn k vars index tree p policy ⟨q,pc,slots⟩ stack m := by
  induction path generalizing slots stack with
  | ok ret term =>
    cases pending
    have value := model.value _ _ term
    exact ⟨true,slots,(Floating.completion_return ret).mpr ⟨rfl,rfl,rfl⟩,
      _, ⟨value.present.symm, fun _ => CallInventory.value_eq_join _ _⟩, value⟩
  | err ret =>
    cases pending
    exact ⟨false,slots,(Floating.completion_return ret).mpr ⟨rfl,rfl,rfl⟩, none, ⟨rfl,by simp⟩, rfl⟩
  | jump site _ ih =>
    apply (ih model pending).before (.ordinary ?_)
    simp [Machine.advance,site,pure,Except.pure]
  | clear site _ ih =>
    refine (ih (model.clear _) pending).before (.ordinary ?_)
    simp [Machine.advance,site,runOp,pure,Except.pure,bind,Except.bind]
  | move site live _ ih =>
    obtain ⟨_, found, value⟩ := model.read live
    refine (ih ((model.clear _).install _ value) pending).before (.ordinary ?_)
    simp [Machine.advance,site,runOp,found,pure,Except.pure,bind,Except.bind]
  | call site found local_ _ ih =>
    exact (ih (model.child ..) (.cons (model.move _) pending)).before (.ordinary (enter_call site (lookup _ _ found) local_))
  | return_ site _ _ ih =>
    cases pending with
    | cons head tail =>
      refine (ih (head.restore model _) tail).before (.ordinary ?_)
      simp only [Machine.advance,site,pure,Except.pure]
      rfl
  | always site calc_ sure _ ih =>
    have h := offer (p := p) (m := m) (stack := stack) (policy := policy) model site calc_
    simp only [Advances, pass, sure, ↓reduceIte] at h
    obtain ⟨_,state,move⟩ := h
    exact (ih state pending).before move
  | cases site calc_ test _ _ iy in_ =>
    have h := offer (p := p) (m := m) (stack := stack) (policy := policy) model site calc_
    simp only [Advances, pass, test, CanReturn, Satisfies, Outcome, decide_eq_true_eq] at h ⊢
    split at h
    · rename_i yes
      obtain ⟨_,update,move⟩ := h
      simp only [yes, ↓reduceIte]
      exact (iy update pending).before move
    · rename_i no
      simp only [no, ↓reduceIte]
      exact (in_ model pending).before h

def Returns (p : Checked) (policy : RunPolicy) (m : Memory) (q : CheckedProc) (args : Slots) (index : Nat)
    (v : Option Value) :=
  ∃ out, Run p policy (Machine.frame q args) [] m v.isSome out m ∧ Publishes index v v.isSome out

theorem unique (a : Publishes index x ok out) (b : Publishes index y ok out) : x = y := by
  cases ok with
  | true => exact (a.2 rfl).symm.trans (b.2 rfl)
  | false =>
    have left : x = none := by simpa using a.1.symm
    have right : y = none := by simpa using b.1.symm
    exact left.trans right.symm

theorem result_iff (code : Program p q index tree) (args : FrameOccupancy.Composition.Inputs p.records q.decl supplied) :
    Returns p policy m q supplied index v ↔ Outcome Root.permitted (inputs supplied) tree v := by
  constructor
  · rintro ⟨out,run,wanted⟩
    obtain ⟨_,_,observed,allowed⟩ := program code args run
    rwa [unique observed wanted] at allowed
  · intro want
    obtain ⟨k, force⟩ := want.enforce
    have h := realize (policy := policy) (m := m) (k := k) code.walk (fun _ _ h => h) (initial_Holds args) .nil
    obtain ⟨_,out,ran,w,pub,val⟩ := h
    cases force w val
    rw [pub.1] at ran
    exact ⟨out,ran,rfl,fun some_ => pub.2 (pub.1.trans some_)⟩

end ViveProofs.Arithmetic.Conversion.Permitted
