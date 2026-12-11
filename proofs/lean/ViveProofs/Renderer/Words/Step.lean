-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body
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

theorem decided_edge (plan : ScalarC.Workers.Bounds q) (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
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

/-- Execute a branch from its actual operand expressions. A decided
    edge can use the bounds obtained on the source history. -/
theorem branch_step (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (readX : readArg slots x = .ok a) (readY : readArg slots y = .ok b)
    (c : ScalarC.Workers.Branch q pc homes pcs f x y yes no block)
    (lx : ∀ e, homes.arg x = some e → WordVal ((State.enter [] store).lookup addr) e a)
    (ly : ∀ e, homes.arg y = some e → WordVal ((State.enter [] store).lookup addr) e b)
    (fetch : w.fetch (Vive.C.label pc) = some block) :
    let dst := if f.eval a b then yes else no
    dst ∈ pcs ∧ w.step addr ⟨Vive.C.label pc,store⟩ = .running ⟨Vive.C.label dst,store⟩ := by
  simp only [Worker.step,fetch]
  cases c with
  | test x y first second =>
    have value_ := cmp f (lx _ x) (ly _ y)
    simp only [branching,branch value_]
    exact ⟨by split <;> assumption,True.intro⟩
  | decided plan folded next =>
    rw [decided_edge plan visit folded readX readY]
    exact ⟨next,rfl⟩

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
    have result := branch_step (store := store) (addr := addr) visit readX readY control
      (fun _ e => arg_value live lhs e readX) (fun _ e => arg_value live rhs e readY) fetch
    simp only [Worker.step,fetch] at result
    rw [result.2]
    exact .next result.1 live

end ViveProofs.Renderer.Words
