-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Application

/-! The conversion result is annotated at its own
    source token and points to the nominal target.
    Its numeric demand records the operand's type. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

private theorem proposal (s v ty) : Silent (Conversions.propose s v ty) := by
  unfold Conversions.propose Conversions.offer
  silence

private theorem converted (ready : Ready q) (slot : x < q.store.size) (dest : Ordinary q.env t)
    (ok : Parser.Reads (Conversions.converted fn e t x) q v z) (m : Model z.store σ) :
    Model q.store σ ∧ σ v = t ∧ Wrote q z σ (conversion fn t (σ x)) := by
  have h := Conversions.convert_operand (op := fn) (a := e) ready slot dest
  unfold Parser.Reads at ok
  rw [ok] at h
  obtain ⟨_,_,made⟩ := h
  have val : σ v = t := (Prod.mk.inj (made.sound m).1).1
  refine ⟨made.move.models m,val,?_⟩
  rw [Conversions.converted_run ready] at ok
  obtain ⟨_,_,hint,marked⟩ := (reads_bind ..).mp ok
  obtain ⟨_,_,req,rest⟩ := (reads_bind ..).mp marked
  obtain ⟨_,_,fresh_,rec_⟩ := (reads_bind ..).mp rest
  obtain ⟨rfl,ink⟩ := note rec_ σ
  rw [val] at ink
  exact (quiet hint σ (proposal ..)).enter ((require req σ).then ((quiet fresh_ σ).enter ink))

theorem domain {args : Array Expr} (use : plan.allowed fn) (head : plan.target fn = some t)
    (each : ∀ a ∈ args, ReadyExpr plan a) : Core plan (.call fn args) := by
  intro q i v z ctx _ ok σ m
  obtain ⟨call_,dest⟩ := ctx.convert _ _ use head
  obtain ⟨u,step,_,eq,read⟩ := Conversions.selection (args := args) ctx.ready call_ i
  unfold Parser.Reads at ok
  rw [read] at ok
  by_cases one : args.size = 1
  · obtain ⟨e,rfl⟩ := Conversions.singleton one
    obtain ⟨expr,arg⟩ := each e (by simp)
    rw [Conversions.applied (Conversions.direct expr)] at ok
    obtain ⟨x,y,init,apply_⟩ := (reads_bind ..).mp ok
    have child := arg.free (ctx.after (Conversions.erased step)) init
    obtain ⟨_,h⟩ := child.growth
    have ty : Ordinary y.env t := (h.env.trans step.same.env).symm ▸ dest
    obtain ⟨model_,val,tail⟩ := converted h.ready child.slot ty apply_ m
    obtain ⟨_,actuals,wrote⟩ := child.paints σ model_
    rw [table_eq step.same.signatures] at actuals
    unfold Display
    rw [val]
    exact ⟨_,.convert head actuals,(compressed eq σ).enter (wrote.then tail)⟩
  rw [Conversions.convertAt,Conversions.convertUsing,dif_neg one] at ok
  cases ok

theorem selected {args : Array Expr} (use : plan.allowed fn) (each : ∀ a ∈ args, ReadyExpr plan a) :
    Core plan (.call fn args) := by
  cases eq : plan.target fn with
  | none => exact call ⟨use,eq⟩ each
  | some t => exact domain use eq each

end ViveProofs.Inference.Bodies.Occurrences
