-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.State

/-! The endpoint check on a named input may look it
    up before reading its expression. The expression
    supplies the recorded binding type at that key. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

private theorem for_name (ctx : Conversions.Input plan q) (v : Local) (n : Token) :
    ∃ z, Blocks.namedEnd n v q = expression (.name n) none z ∧ Change q z [] ∧ Quiet q z := by
  obtain ⟨ty,z,read,step,_,ordinary⟩ := typeOf_stable ctx.ready v.var
  have no : ty.any Blocks.host = false := by
    cases ty with
    | none => rfl
    | some t => obtain ⟨a,rfl⟩ := (ordinary t rfl).1; rfl
  refine ⟨z,?_,step,(type_cell _).success read⟩
  simp [Blocks.namedEnd,Bind.bind,EStateM.bind,read,no]
  rfl

theorem endpoint (expr : Term plan.allowed e) (ctx : Conversions.Input plan q) (ok : Parser.Reads (Blocks.endpoint e) q x z) :
    Paints plan q z e x := by
  cases e
  case name n =>
    rw [Blocks.name_action] at ok
    obtain ⟨v,_,get_,run⟩ := (reads_bind ..).mp ok
    have info := lookup_defines ctx.ready n
    unfold Parser.Reads at get_
    rw [get_] at info
    obtain ⟨_,init⟩ := info
    obtain ⟨_,eq,step,keep⟩ := for_name (ctx.after (Conversions.erased init.state)) v n
    unfold Parser.Reads at run
    rw [eq] at run
    intro σ m
    have start := init.state.then step
    obtain ⟨p,val,w⟩ := (Reader.free (reader expr) (ctx.after (Conversions.erased start)) run).paints σ m
    rw [table_eq start.same.signatures] at val
    exact ⟨p,val,(peek n).success get_ val ((keep σ).enter w)⟩
  all_goals exact (Reader.free (reader expr) ctx ok).paints

end ViveProofs.Inference.Bodies.Occurrences.Statements
