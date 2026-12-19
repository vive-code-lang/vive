-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Bodies
import ViveProofs.CoreSyntax.Refusal.Expansion
import ViveProofs.Diagnostics.SourceRows.Origin

/-! A refusal suffix redirects control to an ordinary refusal exit. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open CoreSyntax.Refusal (rewrite)

private theorem follows (line : Line) : Follows line (rewrite line) := by
  by_cases h : CoreSyntax.Refusal.Request line
  · apply Follows.new
    refine ⟨by rw [CoreSyntax.Refusal.rewrite_line h],?_⟩
    rw [CoreSyntax.Refusal.rewrite_asked h]
    intro bad
    have size := congrArg List.length bad
    simp at size
  · rw [CoreSyntax.Refusal.rewrite_same h]
    exact .refl _

private theorem rows (d : Proc) : All (Source d) (d.body.map rewrite) := by
  intro row hit
  obtain ⟨line,member,rfl⟩ := Array.mem_map.mp hit
  exact (Source.original member).follows (follows line)

theorem expanded (d : Proc) : Carries d (expandRefusals d) := by
  generalize he : expandRefusals d = q
  cases CoreSyntax.Refusal.expand_iff.mp he with
  | idle _ => exact Carries.refl _
  | reused _ _ => exact ⟨rfl,rows d⟩
  | appended first _ =>
    obtain ⟨_,i,hi,eq,_⟩ := first
    have src := Source.original (Array.mem_iff_getElem.mpr ⟨i,hi,eq⟩)
    refine ⟨rfl,All.push.mpr ⟨rows d,src.new ⟨rfl,?_⟩⟩⟩
    simp [CoreSyntax.Refusal.errorLine,Line.words,Vive.Source.Instruction.words]

theorem routing (s : Admission.CallScope) (b : Elaboration.Body) : Carries b.decl (s.apply b).decl := by
  refine ⟨rfl,fun _ hit => ?_⟩
  obtain ⟨pc,hit⟩ := Array.mem_iff_getElem?.mp hit
  rw [s.lineAt] at hit
  obtain ⟨line,src,rfl⟩ := Option.map_eq_some'.mp hit
  apply Source.body pc src
  split
  · unfold Admission.routedLine
    split <;> try exact .refl _
    split <;> try exact .refl _
    exact .new ⟨rfl,by simp [Line.words,Vive.Source.Instruction.words]⟩
  · exact .refl _

end ViveProofs.Diagnostics.SourceRows
