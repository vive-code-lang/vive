-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Permitted.Step

/-!
# Executing a prescribed payload policy

The value from a valid source prediction admits the uniform
payload rule. Installing the resulting bits gives a concrete
machine step and the corresponding symbolic successor under
that rule. Deterministic control tests, copies and ordinary
word actions use the same successor as the reference.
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

def Advances (k : Nat) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots)
    (a : Action) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (pc yes no : Nat)
    (stack : List Machine.Continuation) (m : Memory) :=
  if pass vars a then ∃ next, Holds (Uniform k) vars (update tbl a) next ∧
    Machine.Permitted p policy ⟨q,pc,slots⟩ stack m (.next ⟨q,yes,next⟩ stack m)
  else Machine.Permitted p policy ⟨q,pc,slots⟩ stack m (.next ⟨q,no,slots⟩ stack m)

theorem offer_scalar (model : Holds (Uniform k) vars tbl slots) (site : q.code[pc]? = some (.step (.scalar d op) y n))
    (calc_ : scalar? tbl d op = some a) : Advances k vars tbl slots a p policy q pc y n stack m := by
  rcases picks model calc_ with ⟨i,t,v,rfl,rfl,read,value⟩ | ⟨pred,input,produces⟩
  · refine ⟨_,model.install _ value,.ordinary ?_⟩
    simp [Machine.advance, site, runOp, scalarResult, read, bind, Except.bind, pure, Except.pure]
  · obtain ⟨v,choice⟩ := input.uniform k
    have allowed : Machine.Permitted p policy ⟨q,pc,slots⟩ stack m
        (.next (Floating.successor ⟨q,pc,slots⟩ d y n v) stack m) :=
      (input.permitted_iff site).mpr ⟨v,choice.allows,rfl⟩
    have result := install model produces choice
    unfold Advances
    split
    · rw [if_pos (by assumption)] at result
      obtain ⟨_,rfl,next⟩ := result
      exact ⟨_,next,allowed⟩
    · rw [if_neg (by assumption)] at result
      subst v
      exact allowed

theorem offer (model : Holds (Uniform k) vars tbl slots) (site : q.code[pc]? = some (.step op y n))
    (calc_ : action? tbl op = some a) : Advances k vars tbl slots a p policy q pc y n stack m := by
  rcases classify (m := m) (policy := policy) model.word model.octets model.patterns calc_ with ⟨_,_,rfl,scalar_⟩ | ⟨_,writes,exec⟩
  · exact offer_scalar model site scalar_
  have go := advance_action (p := p) (stack := stack) site calc_ exec
  unfold Advances
  split
  · rw [if_pos (by assumption)] at go
    exact ⟨_,committed model writes,.ordinary go⟩
  · rw [if_neg (by assumption)] at go
    exact .ordinary go

end ViveProofs.Arithmetic.Conversion.Permitted
