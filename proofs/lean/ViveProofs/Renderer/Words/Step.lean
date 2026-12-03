-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Narrow
import ViveProofs.Renderer.Words.Branches
import ViveProofs.Renderer.Words.Progress

/-! A complete labeled block that writes or compares words. -/

namespace ViveProofs.Renderer.Words
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers (WordRule branching assignment)
variable {w : Worker} {addr : Address} {store : Store} {slots : Slots} {pc yes no : Nat} {q : CheckedProc}

private theorem assign {v : Variable} (ready : store (addr v.place) = some ⟨v.ty,old,true⟩)
    (h : Eval ((State.enter [] store).lookup addr) e ty n) (fit : v.ty.Fits n) :
    (Fragment.mk [] [.assign (.outer v.place) e] (Vive.C.label yes)).exec addr store =
      some ⟨Vive.C.label yes,writeVar store addr v n⟩ :=
  assign_var ready h fit

private theorem branch (h : Test ((State.enter [] store).lookup addr) c b) :
    (Fragment.mk [] [.branch c (Vive.C.label yes)] (Vive.C.label no)).exec addr store =
      some ⟨Vive.C.label (if b then yes else no),store⟩ := by
  rw [Fragment.exec_specified, execute_cons, branch_exec h]
  cases b <;> rfl

private theorem decided_edge (plan : ScalarC.Workers.Bounds q) (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (decided : ScalarC.Workers.decided plan pc f x y yes no = some dst)
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b) :
    (if f.eval a b then yes else no) = dst := by
  unfold ScalarC.Workers.decided at decided
  by_cases same : yes = no
  · simpa [same] using decided
  rw [if_neg same] at decided
  by_cases self : x = y
  · subst y
    cases Except.ok.inj (left.symm.trans right)
    cases f <;> simpa [IR.Cmp.eval] using decided
  rw [if_neg self] at decided
  obtain ⟨flag,condition,eq⟩ := Option.map_eq_some'.mp decided
  rwa [Branches.decided condition visit left right]

theorem matched (types : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (rule : WordRule q pc w pcs ins block) (hit : q.code[pc]? = some ins)
    (fetch : w.fetch (Vive.C.label pc) = some block) (sep : Distinct w addr) (live : Aligned w addr store slots)
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    Related q w pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩) := by
  simp only [Worker.step,fetch]
  cases rule with
  | @assign e dst v yes _ f typed target var ty next =>
    have reads := ready.reads types hit
    rw [retire_formula] at reads
    obtain ⟨n,got⟩ := formula_reads typed reads ready.supplied live
    rw [formula_advance hit got] at ran
    cases ran
    obtain ⟨_,expr⟩ := Narrow.target_eval (temps := (State.enter [] store).locals) visit live typed target got
    have fit : v.ty.Fits n.toNat := ty.symm ▸ word_range n
    obtain ⟨_,ready⟩ := live.allocated var
    have assigned := assign (yes := yes) ready expr fit
    simp only [assignment, assigned]
    exact .next next (live.put sep var fit (ty.symm ▸ payload_word n))
  | @branch x y f yes no _ lhs rhs control =>
    obtain ⟨a,b,readX,readY⟩ := branch_inputs hit ran
    rw [branch_advance hit readX readY] at ran
    cases ran
    cases control with
    | test left right ok err =>
      let temps := (State.enter [] store).locals
      have test := cmp (get := (State.enter [] store).lookup addr) f
        (arg_value (temps := temps) live lhs left readX) (arg_value (temps := temps) live rhs right readY)
      simp only [branching,branch test]
      exact .next (by split <;> assumption) live
    | decided plan folded next =>
      rw [decided_edge plan visit folded readX readY]
      exact .next next live

end ViveProofs.Renderer.Words
