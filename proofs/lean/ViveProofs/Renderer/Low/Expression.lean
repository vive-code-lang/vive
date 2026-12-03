-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Low.Storage

/-! Justify the C expression and the implicit destination conversion.
    The demand certificate supplies the connection between evaluating
    the projected operands and projecting the full Reference result. -/
namespace ViveProofs.Renderer.Low
open Vive.Core Reference Native
open WordDemand (Mask narrow project projectCell stored)
open Vive.C.Scalar
open Renderer.Workers (Aligned)
open ScalarC.Low (Expression Inputs ty homes reduced)
open ScalarC.Workers (layout Formula)
variable {mask : Mask} {s : Slots} {w : Worker} {addr : Address} {store : Store}
variable {f : Formula} {e : Expr} {q : CheckedProc} {pc dst yes no : Nat} {v : UInt64}

private theorem low_eval {get : Lookup} (operands : Words.Narrow.Operands (layout w) get s f)
    (term : reduced w f = some e) (got : Words.value s f = .ok v) :
    ∃ t, Eval get e t v.toUInt32.toNat := by
  cases f with
  | word a =>
    cases a with
    | reg => contradiction
    | lit k =>
      cases got
      cases Option.some.inj term
      exact ⟨.u64,eval_literal (by simpa using word_range v.toUInt32.toUInt64)⟩
  | binary op x y =>
    by_cases mod : LowWord.modular op = true
    · simp only [reduced,mod,guard,if_true] at term
      obtain ⟨_,_,term⟩ := Option.bind_eq_some.mp term
      obtain ⟨_,hx,rest⟩ := Option.bind_eq_some.mp term
      obtain ⟨_,hy,expr⟩ := Option.bind_eq_some.mp rest
      obtain ⟨_,left,got⟩ := Result.bind_ok got
      obtain ⟨_,right,eq⟩ := Result.bind_ok got
      cases eq
      obtain ⟨_,a⟩ := operands x (.head _) hx left
      obtain ⟨_,b⟩ := operands y (.tail _ (.head _)) hy right
      cases Option.some.inj expr
      exact ⟨.u32,Words.LowBits.modular (Words.LowBits.cast a) (Words.LowBits.cast b) mod⟩
    · simp only [reduced,guard,if_neg mod] at term
      contradiction
  | zeros | select => contradiction

theorem converted_value (visit : Vive.Analysis.Visit (RawStep q policy) start pc s)
    (live : Aligned w addr store (project mask s)) (uses : Inputs mask w f)
    (rhs : Expression q pc mask w dst f e) (got : Words.value (project mask s) f = .ok v) :
    ∃ t n, Eval ((State.mk store temps).lookup addr) e t n ∧
      (ty mask dst).convert n = (stored mask dst v).toNat := by
  have physical : Words.Narrow.Operands (layout w) ((State.mk store temps).lookup addr) (project mask s) f :=
    fun x mem {_ _} => raw live (uses x mem)
  cases rhs with
  | original valid =>
    obtain ⟨t,found⟩ := Words.Narrow.rendered_of (bounded visit)
      (fun x mem {_ _} => wide live (uses x mem)) physical valid got
    exact ⟨t,_,found,convert ..⟩
  | reduced small expr =>
    obtain ⟨t,found⟩ := low_eval physical expr got
    refine ⟨t,_,found,?_⟩
    simpa [stored,small] using convert_id (fits mask dst v)

theorem project_result (c : WordDemand.Certificate q plan)
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc s)
    (hit : q.code[pc]? = some (.step (f.source dst) yes no))
    (got : Words.value s f = .ok n) (alt : Words.value (project c.mask s) f = .ok v) :
    project c.mask (s.set! dst (some (.word n))) =
      (project c.mask s).set! dst (some (.word (stored c.mask dst v))) := by
  obtain ⟨next,ran,_,_,eq⟩ := c.step_on_visit visit hit (Words.formula_run (m := {}) got)
  rw [Words.formula_run alt] at ran
  cases ran
  simpa only [WordDemand.project_set,WordDemand.project_twice,projectCell] using eq.symm

theorem compare_inputs (c : WordDemand.Certificate q plan)
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc s)
    (hit : q.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) :
    readArg (project c.mask s) x = .ok a ∧ readArg (project c.mask s) y = .ok b := by
  obtain ⟨uses,found,ok⟩ := c.reads_at hit
  have eq : [(x,WordDemand.Need.full),(y,.full)] = uses := by simpa [WordDemand.reads] using found
  subst uses
  rw [WordDemand.project_read c.mask left,WordDemand.project_read c.mask right,
    WordDemand.operand_on_visit plan (need := .full) visit left (ok _ (by simp)) trivial,
    WordDemand.operand_on_visit plan (need := .full) visit right (ok _ (by simp)) trivial]
  exact ⟨rfl,rfl⟩

end ViveProofs.Renderer.Low
