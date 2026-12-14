-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Permitted.Picks
import ViveProofs.Arithmetic.Conversion.Permitted.Ordinary

/-!
# Preserving a symbolic frame after a permitted operation

A successful instruction extends the symbolic table with the
chosen value and resumes the completed run at the success label.
A rejected width test continues with the same table and source
slots. Ordinary word operations and scalar copy have exact
results even when other slots carry arithmetic NaNs.
-/

namespace ViveProofs.Arithmetic.Conversion.Permitted

open Vive.Core Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Floating (Calculates Root Prediction Completion)
variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {p : Checked}
variable {q : CheckedProc} {pc : Nat} {stack : List Machine.Continuation} {policy : RunPolicy}
variable {m final : Memory} {ok : Bool} {out : Slots}

def Continues (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots)
    (a : Action) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (yes no : Nat)
    (stack : List Machine.Continuation) (m : Memory) (ok : Bool) (out : Slots) (final : Memory) :=
  if pass vars a then ∃ next, Holds Root.permitted vars (update tbl a) next ∧ Run p policy ⟨q,yes,next⟩ stack m ok out final
  else Run p policy ⟨q,no,slots⟩ stack m ok out final

theorem chosen (model : Holds Root.permitted vars tbl slots) (produce : Produces Root.permitted vars d a pred)
    (choice : pred.permitted v)
    (run : Run p policy (Floating.successor ⟨q,pc,slots⟩ d y n v) stack m ok out final) :
    Continues vars tbl slots a p policy q y n stack m ok out final := by
  have value := install model produce ((Arithmetic.Floating.Chooses.any _).mpr choice)
  unfold Continues
  split
  · rw [if_pos (by assumption)] at value
    obtain ⟨_,rfl,next⟩ := value
    exact ⟨_, next, run⟩
  · rw [if_neg (by assumption)] at value
    subst v
    exact run

theorem scalar (model : Holds Root.permitted vars tbl slots) (site : q.code[pc]? = some (.step (.scalar d op) y n))
    (calc_ : scalar? tbl d op = some a) (run : Run p policy ⟨q,pc,slots⟩ stack m ok out final) :
    Continues vars tbl slots a p policy q y n stack m ok out final := by
  rcases picks model calc_ with ⟨i,t,v,rfl,rfl,read,allowed⟩ | ⟨pred,input,produces⟩
  · refine ⟨_, model.install _ allowed, after run site rfl ?_⟩
    simp [Machine.advance, site, runOp, scalarResult, read, bind, Except.bind, pure, Except.pure]
  · obtain ⟨_, _, inputs, choice, tail⟩ := (Floating.completion_iff input.isFloating site).mp run
    cases input.unique inputs
    exact chosen model produces choice tail

theorem step (model : Holds Root.permitted vars tbl slots) (site : q.code[pc]? = some (.step op y n))
    (calc_ : action? tbl op = some a) (run : Run p policy ⟨q,pc,slots⟩ stack m ok out final) :
    Continues vars tbl slots a p policy q y n stack m ok out final := by
  rcases classify (m := m) (policy := policy) model.word model.octets model.patterns calc_ with ⟨_,_,rfl,scalar_⟩ | ⟨plain,writes,exec⟩
  · exact scalar model site scalar_ run
  have go := after run site (unchanged plain) (advance_action site calc_ exec)
  unfold Continues
  split
  · rw [if_pos (by assumption)] at go
    exact ⟨_,committed model writes,go⟩
  · rw [if_neg (by assumption)] at go
    exact go

end ViveProofs.Arithmetic.Conversion.Permitted
