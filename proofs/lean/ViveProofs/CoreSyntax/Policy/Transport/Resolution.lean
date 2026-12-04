-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Placement

/-! The recorded preparation plan fixes the operation selected at
    the original PC. A refusal suffix may redirect its source
    words while preserving every annotation on that line. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core
open Diagnostics.Sites (Path)

def metadata (line : Line) := {line with content := .text []}

structure Prepared (b : Check.Elaboration.Body) (pc : Nat) (src : Line) (op : Op) (edge : Check.Continuation) : Prop where
  row : ∃ line, b.decl.body[pc]? = some line ∧ metadata line = metadata src
  plan : b.callAt pc = some (op,edge)

private def redirect (line : Line) := if Check.refusalRequest line then
  {line with content := line.words.dropLast ++ ["else",Check.refusalLabel]} else line

private theorem redirected {pc : Nat} (hit : d.body[pc]? = some ln) :
    ∃ line, (Check.expandRefusals d).body[pc]? = some line ∧ metadata line = metadata ln := by
  unfold Check.expandRefusals
  split
  · rename_i first _
    let extra := {location := first.location,content := ["return","err"] : Line}
    let target := d.body.findIdx? (·.words == ["return","err"])
    change ∃ line, (if target.isSome then d.body.map redirect else (d.body.map redirect).push extra)[pc]? = some line ∧ metadata line = metadata ln
    have bound : pc < (d.body.map redirect).size := by simpa using (Array.getElem?_eq_some_iff.mp hit).1
    have read : (d.body.map redirect)[pc]? = some (redirect ln) := by simp [hit]
    refine ⟨redirect ln,?_,?_⟩
    · split
      · exact read
      · rw [Array.getElem?_push_lt bound,←getElem?_pos (d.body.map redirect) pc bound]; exact read
    · unfold redirect
      split <;> rfl
  · exact ⟨ln,hit,rfl⟩

variable {o : Admission.Origin} {s : Path o}

theorem Prepared.decoded (h : Prepared s.prepared pc ln op edge) :
    ∃ line, metadata line = metadata ln ∧ StepAt s.resolver.decl s.code pc line op := by
  obtain ⟨row,at_,same⟩ := h.row
  obtain ⟨line,here,keep⟩ := redirected at_
  have hit : s.resolver.decl.body[pc]? = some line := here
  obtain ⟨ins,code,decoded⟩ := s.decoded.at_index hit
  have inv := Decode.resolveLine_iff.mpr decoded.1
  have plan : s.resolver.prepared.callAt pc = some (op,edge) := h.plan
  rw [plan] at inv
  obtain ⟨y,n,_,rfl⟩ := Decode.prepared_iff.mp inv
  exact ⟨line,keep.trans same,hit,y,n,code⟩

theorem Prepared.allocated (h : Prepared s.prepared pc ln (.call name ts args ws) edge) (f : o.Frame q s.candidate) :
    ∃ i line windows, metadata line = metadata ln ∧ Passage s pc i line (.call name ts args ws) ∧
      StepAt q.decl q.code i line (.call name ts args windows) := by
  obtain ⟨line,keep,ready⟩ := h.decoded
  obtain ⟨i,path⟩ := step s ready
  obtain ⟨windows,at_⟩ := path.call f
  exact ⟨i,line,windows,keep,path,at_⟩

end ViveProofs.CoreSyntax.Policy.Transport
