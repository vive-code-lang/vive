-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Placement
import ViveProofs.CoreSyntax.Refusal.Body

/-! The recorded preparation plan fixes the operation selected at
    the original PC. A refusal suffix may Refusal.rewrite its source
    words while preserving every annotation on that line. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core
open Diagnostics.Sites (Path)

def metadata (line : Line) := {line with content := .text []}

open Vive.Source (Invocation)

def sent (from_ : Invocation) (operands : Option (List String)) (cleanup : Bool) : Invocation :=
  {from_ with binding := {from_.binding with operands},edge := if cleanup then from_.edge.insertOnSuccess else from_.edge}

/-- Operand preparation can replace actuals and insert a success
    cleanup. The request keeps its target and grant selectors. -/
structure Written (source row : Line) (edge : Check.Continuation) : Prop where
  notes : metadata row = metadata source
  payload : ∃ request actuals cleanup, source.content.call? = .ok (some request) ∧
    row.content = .invoke (sent request actuals cleanup) ∧ edge = (sent request actuals cleanup).edge

structure Prepared (b : Check.Elaboration.Body) (pc : Nat) (src : Line) (op : Op) (edge : Check.Continuation) : Prop where
  written : ∃ line, b.decl.body[pc]? = some line ∧ Written src line edge
  plan : b.callAt pc = some (op,edge)

theorem Prepared.row (h : Prepared b pc src op edge) : ∃ line, b.decl.body[pc]? = some line ∧ metadata line = metadata src := by
  obtain ⟨ln,hit,proof⟩ := h.written
  exact ⟨ln,hit,proof.notes⟩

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
    ∃ i line windows, metadata line = metadata ln ∧ Passage s pc i line (.call name ts args ws) ∧
      StepAt q.decl q.code i line (.call name ts args windows) := by
  obtain ⟨line,keep,ready⟩ := h.decoded
  obtain ⟨i,path⟩ := step s ready
  obtain ⟨windows,at_⟩ := path.call f
  exact ⟨i,line,windows,keep,path,at_⟩

end ViveProofs.CoreSyntax.Policy.Transport
