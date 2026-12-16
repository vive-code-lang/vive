-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Placement
import ViveProofs.CoreSyntax.Policy.Transport.Preparation
import ViveProofs.CoreSyntax.Refusal.Body

/-! The recorded preparation plan fixes the operation selected at
    the original PC. A refusal suffix may rewrite the source
    words while preserving every annotation on that line. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core
open Diagnostics.Sites (Path)

private theorem note (x : Line) : metadata (Refusal.rewrite x) = metadata x := by
  unfold Refusal.rewrite; split <;> rfl

variable {o : Admission.Origin} {s : Path o}

theorem Prepared.decoded (h : Prepared s.prepared pc ln op edge) :
    ∃ line, metadata line = metadata ln ∧ StepAt s.resolver.decl s.code pc line op := by
  obtain ⟨row,at_,same⟩ := h.row
  have routed := o.scope.lineAt s.prepared pc
  rw [at_] at routed
  let row' := (if o.scope.closed.contains s.prepared.decl.name then Admission.routedLine pc else id) row
  have note' : metadata row' = metadata row := by
    unfold row'
    split <;> try rfl
    unfold Admission.routedLine
    split <;> try rfl
    split <;> rfl
  let line := Refusal.rewrite row'
  have keep := (note row').trans note'
  have hit : s.resolver.decl.body[pc]? = some line := (Refusal.expanded _).original routed
  obtain ⟨ins,code,decoded⟩ := s.decoded.at_index hit
  have inv := Decode.resolveLine_iff.mpr decoded.1
  have plan := o.scope.callAt s.prepared pc
  rw [h.plan] at plan
  change s.resolver.prepared.callAt pc = _ at plan
  rw [plan] at inv
  obtain ⟨y,n,_,rfl⟩ := Decode.prepared_iff.mp inv
  exact ⟨line,keep.trans same,hit,y,n,code⟩

theorem Prepared.allocated (h : Prepared s.prepared pc ln (.call name ts args ws) edge) (f : o.Frame q s.candidate) :
    ∃ i line, ∃ reads : ReadMap, metadata line = metadata ln ∧ Passage s pc i line (.call name ts args ws) ∧
      reads.Typed q.decl.slots.toArray ∧ StepAt q.decl q.code i (ordered s (.call name ts args ws) line) (.call name ts args (ws.map reads.window)) := by
  obtain ⟨line,keep,ready⟩ := h.decoded
  obtain ⟨i,path⟩ := step s ready
  obtain ⟨reads,typed,made⟩ := path.emitted f
  rw [ReadMap.call] at made
  exact ⟨i,line,reads,keep,path,typed,made⟩

end ViveProofs.CoreSyntax.Policy.Transport
