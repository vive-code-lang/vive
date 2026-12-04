-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Issued
import ViveProofs.Typing.Allocation

/-! Every resolved operation and its complete row occur in the
    same span of the field placement. Lifetime insertion keeps
    that operation at its position. SSA rewrites its reads. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core
open Diagnostics.Sites

def StepAt (d : Proc) (code : Array Instr) (pc : Nat) (ln : Line) (op : Op) :=
  d.body[pc]? = some ln ∧ ∃ y n, code[pc]? = some (.step op y n)

private def row (op : Op) (ln : Line) := pair (.step op 0 0) ln

theorem step_iff : StepAt d code pc ln op ↔ (view code d.body)[pc]? = some (row op ln) := by
  constructor
  · rintro ⟨src,y,n,h⟩
    have old := Diagnostics.Sites.get h src
    exact old
  · intro h
    obtain ⟨ins,l,read,here,act⟩ := locate h
    have where_ : l = ln := (Prod.mk.inj act).2
    cases where_
    have shape := (Prod.mk.inj act).1
    cases ins <;> try contradiction
    cases (IR.Instruction.step.inj shape).1
    exact ⟨here,_,_,read⟩

variable {o : Admission.Origin}

structure Passage (s : Path o) (pc i : Nat) (ln : Line) (op : Op) : Prop where
  resolved : StepAt s.resolver.decl s.code pc ln op
  span : At (Fields.entry s.prepared.places s.resolver.decl)
    (Fields.steps s.prepared.places o.scope s.resolver.decl s.code) pc i (row op ln)
  placed : StepAt s.placed.decl s.placed.code i ln op
  candidate : StepAt s.candidate.decl s.candidate.code i ln op

private theorem lifetime (s : Path o) (h : StepAt s.placed.decl s.placed.code i ln op) :
    StepAt s.candidate.decl s.candidate.code i ln op := by
  unfold Path.candidate Admission.Origin.candidate Admission.Body.elaborate
  by_cases skip : s.placed.decl.nativeLeaf.isSome || s.placed.decl.isMethod <;> simp only [skip,↓reduceIte]
  · exact h
  · exact step_iff.mpr ((Loans.elaborated s.placedWidth _ _).get (step_iff.mp h))

theorem step (s : Path o) (h : StepAt s.resolver.decl s.code pc ln op) : ∃ i, Passage s pc i ln op := by
  obtain ⟨y,n,at_⟩ := h.2
  obtain ⟨i,range_,view_⟩ := Fields.retained (plan := s.prepared.places) (scope := o.scope) s.decoded.length at_ h.1
  have lower : StepAt s.placed.decl s.placed.code i ln op := step_iff.mpr view_
  exact ⟨i,h,range_,lower,lifetime s lower⟩

theorem Passage.emitted {s : Path o} (h : Passage s pc i ln op) (f : o.Frame q s.candidate) :
    ∃ r : ReadMap, StepAt q.decl q.code i ln (r.operation op) := by
  obtain ⟨row,y,n,code⟩ := h.candidate
  obtain ⟨r,issued⟩ := f.reads i
  have keep := congrArg Proc.body f.decl
  change q.decl.body = s.candidate.decl.body at keep
  exact ⟨r,keep.symm ▸ row,y,n,by simp [issued,code,ReadMap.instruction]⟩

theorem Passage.call {s : Path o} (h : Passage s pc i ln (.call name ts args ws)) (f : o.Frame q s.candidate) :
    ∃ windows, StepAt q.decl q.code i ln (.call name ts args windows) := by
  obtain ⟨r,made⟩ := h.emitted f
  rw [Typing.Allocation.map_call] at made
  exact ⟨_,made⟩

end ViveProofs.CoreSyntax.Policy.Transport
