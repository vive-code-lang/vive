-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Bodies
import ViveProofs.Diagnostics.SourceRows.Origin

/-! A refusal suffix redirects control to an ordinary refusal exit. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

private def redirect (line : Line) := if refusalRequest line then
  {line with content := line.words.dropLast ++ ["else",refusalLabel]} else line

private theorem follows (line : Line) : Follows line (redirect line) := by
  unfold redirect
  split
  · apply Follows.new
    refine ⟨rfl,fun eq => ?_⟩
    have size := congrArg List.length eq
    change (line.words.dropLast ++ ["else",refusalLabel]).length = 1 at size
    simp at size
  · exact .refl _

private theorem rows (d : Proc) : All (Source d) (d.body.map redirect) := by
  intro row hit
  obtain ⟨line,member,rfl⟩ := Array.mem_map.mp hit
  exact (Source.original member).follows (follows line)

theorem expanded (d : Proc) : Carries d (expandRefusals d) := by
  unfold expandRefusals
  split
  · rename_i first hit
    have source : Source d first := Source.original (Array.mem_of_find?_eq_some hit)
    refine ⟨rfl,?_⟩
    let inserted : Line := {location := first.location,content := ["return","err"]}
    let target := d.body.findIdx? (·.words == ["return","err"])
    change All (Source d) (if target.isSome then d.body.map redirect else (d.body.map redirect).push inserted)
    split
    · exact rows d
    · exact All.push.mpr ⟨rows d, source.new ⟨rfl,by simp [inserted,Line.words,Vive.Source.Instruction.words]⟩⟩
  · exact Carries.refl _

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
