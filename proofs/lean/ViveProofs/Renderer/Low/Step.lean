-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Low.Division
import ViveProofs.Renderer.Workers.Execution

/-! Compare a Reference step on full words to an actual C block on
    projected words. The source-side visit supplies the bounds and the
    typing derivation supplies the live values. -/
namespace ViveProofs.Renderer.Low
open Vive.Core Reference Native Reference.Machine
open WordDemand (project stored)
open Vive.C.Scalar
open Renderer.Workers (Steps Distinct writeVar)
open ScalarC.Low (Certificate)
open ScalarC.Workers (assignment)
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store}

private theorem assign {v : Variable} (ready : store (addr v.place) = some ⟨v.ty,old,true⟩)
    (h : Eval ((State.enter [] store).lookup addr) e ty n) :
    (Fragment.mk [] [.assign (.outer v.place) e] (Vive.C.label yes)).exec addr store =
      some ⟨Vive.C.label yes,writeVar store addr v (v.ty.convert n)⟩ :=
  Workers.assign_convert ready h

theorem steps (cert : Certificate q w) (sep : Distinct w addr) (typed : Typing.WellTyped graph root notes) :
    Steps (project cert.demand.mask) graph root notes q policy start w cert.pcs addr m := by
  intro pc slots store visit atPC ready live
  obtain ⟨_,_,hit,fetch,rule⟩ := cert.points _ atPC
  cases rule with
  | @ret ok =>
    refine ⟨.stop (.returned ok slots) m,?_,True.intro,?_⟩
    · simp [advance,hit,pure,Except.pure]
    · simp only [Worker.step,fetch]
      exact .done live
  | @jump dst next =>
    refine ⟨.next ⟨q,dst,slots⟩ [] m,?_,ready.next typed hit .jump ready.supplied,?_⟩
    · simp [advance,hit,pure,Except.pure]
    · simp only [Worker.step,fetch]
      exact .next next live
  | @write dst e var yes _ f uses expr slot kind next =>
    have inputs := ready.reads typed hit
    rw [Words.retire_formula] at inputs
    have full : Words.Readable slots f := fun x mem =>
      readable live (uses x mem) (fun i eq => ready.supplied i (Words.formula_inputs inputs (eq ▸ mem)))
    have low : Words.Readable (project cert.demand.mask slots) f := by
      intro x mem
      obtain ⟨_,got⟩ := full x mem
      exact ⟨_,WordDemand.project_read _ got⟩
    obtain ⟨n,got⟩ := Words.formula_reads_of full
    obtain ⟨v,value⟩ := Words.formula_reads_of low
    refine ⟨_,Words.formula_advance hit got,Words.write_ready typed ready hit,?_⟩
    obtain ⟨_,_,evaluated,same⟩ := converted_value (temps := (State.enter [] store).locals) visit live uses expr value
    rw [←kind] at same
    obtain ⟨_,alloc⟩ := live.allocated slot
    have assigned := assign (yes := yes) alloc evaluated
    simp only [Worker.step,fetch,assignment,assigned,same]
    apply Workers.RelatedBy.next next
    rw [project_result cert.demand visit hit got value]
    exact live.put sep slot (kind.symm ▸ fits _ _ _) (payload ..)
  | division checked => exact Division.step cert.demand typed ready hit visit checked fetch sep live
  | @compare x y cmp yes no _ lhs rhs target =>
    have both := Words.compare_uses typed ready hit
    obtain ⟨a,l⟩ := readable live lhs (fun i eq => ready.supplied i (both i (by simp [Words.ids,eq])))
    obtain ⟨b,r⟩ := readable live rhs (fun i eq => ready.supplied i (both i (by simp [Words.ids,eq])))
    obtain ⟨px,py⟩ := compare_inputs cert.demand visit hit l r
    obtain ⟨next,edge⟩ := Words.branch_step (store := store) (addr := addr) visit l r target
      (fun _ link => wide live lhs link px) (fun _ link => wide live rhs link py) fetch
    refine ⟨_,Words.branch_advance hit l r,Words.compare_ready typed ready hit (cmp.eval a b),?_⟩
    rw [edge]
    exact .next next live

end ViveProofs.Renderer.Low
