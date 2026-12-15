-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Resolve
import ViveProofs.Execution.Specialization.Names
import ViveProofs.Diagnostics.Specialization.Decode

/-! The checked row and its source tokens agree on the need for key lowering. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open CoreSyntax Diagnostics.Sites
open Diagnostics.SourceRows (IsCall)
open Diagnostics.Specialization (raw)
variable {i : Nat} {line : Line}

def Plain (ins : Instr) := KeyLower.keyOperand? ins = none

theorem plain_iff : Plain (.step op y n) ↔ LocalOp op := by cases op <;> rfl

/-- The reifier replaces calls and structural operations with new commands. -/
def RetainsText : Instr → Prop
  | .step op .. => LocalOp op ∧ ¬IsCall op
  | _ => True

private theorem control (h : Decode.Control label ws ins) : Plain ins ∧ Ground w (ws.takeWhile Decode.operand) := by
  cases h
  all_goals refine ⟨rfl,Ground.plain ?_⟩
  all_goals simp [Decode.operand,heads]

private theorem operand (cut : CoreSyntax.Cut Decode.operand line.words ws tail) : raw line = ws :=
  congrArg Prod.fst ((span_eq _ _).symm.trans cut.read)

private theorem primitive (legal : Decode.Primitive p (OperandScope.ofProc d) ws op types table) (here : LocalOp op) :
    Ground (WordSlot d.slots) ws := by
  cases table
  · by_cases layout : Decode.Layout ws
    · obtain ⟨q,_,_,rfl⟩ := layout
      exact Ground.plain (by cases q <;> simp [heads,Vive.Source.LayoutQuery.op])
    have src := Decode.ordinary (p := p) (s := OperandScope.ofProc d) (types := types) layout
    exact (ground (src.symm.trans legal) here).mono (fun _ ⟨_,i,t⟩ => from_index i t)
  obtain ⟨_,_,rfl,_⟩ := legal
  exact Ground.plain (by simp [heads])

theorem decoded {s : Path o} (ins : s.code[i]? = some item) (row : s.resolver.decl.body[i]? = some line)
    (copy : RetainsText item) : Ground (WordSlot s.resolver.input.slots) (raw line) := by
  obtain ⟨_,issue,source,_⟩ := s.decoded.at_index row
  cases Option.some.inj (issue.symm.trans ins)
  change Decode.Resolution _ _ _ _ _ _ ((o.scope.apply s.prepared).callAt i) _ at source
  rw [Admission.CallScope.callAt] at source
  cases call : s.prepared.callAt i
  · rw [call] at source
    rcases source with direct|⟨_,_,_,_,cut,load,_,_,_,rfl⟩
    · exact (control direct).2
    rw [operand cut]
    exact primitive load copy.1
  rw [call] at source
  rename_i pair
  obtain ⟨op,edges⟩ := pair
  obtain ⟨_,_,_,rfl⟩ := source
  exact (copy.2 (Diagnostics.SourceRows.invocation s.prepare call)).elim

theorem grounded {s : Path o} (ins : s.code[i]? = some item) (row : s.resolver.decl.body[i]? = some line)
    (ready : Ground (WordAt s.resolver.operands) line.words) : Plain item := by
  obtain ⟨_,issue,source,_⟩ := s.decoded.at_index row
  cases Option.some.inj (issue.symm.trans ins)
  change Decode.Resolution _ _ _ _ _ _ ((o.scope.apply s.prepared).callAt i) _ at source
  rw [Admission.CallScope.callAt] at source
  cases call : s.prepared.callAt i
  · rw [call] at source
    rcases source with direct|⟨_,words,_,_,cut,load,_,_,_,rfl⟩
    · exact (control (w:=WordAt s.resolver.operands) direct).1
    rw [cut.source] at ready
    apply plain_iff.mpr
    cases table : line.literalTable <;> rw [table] at load
    · by_cases layout : Decode.Layout words
      · obtain ⟨q,_,_,rfl⟩ := layout
        obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := (Decode.layout_iff q).mp load
        rfl
      simp only [Decode.Primitive,Decode.ordinary layout] at load
      have frag := ready.resolve (p:=s.resolver.program) cut.items
      unfold Ensures at frag
      exact frag _ load
    obtain ⟨_,_,_,_,_,rfl⟩ := load
    rfl
  rw [call] at source
  rename_i pair
  obtain ⟨op,edges⟩ := pair
  obtain ⟨_,_,_,rfl⟩ := source
  cases Diagnostics.SourceRows.invocation s.prepare call
  rfl

end ViveProofs.Execution.Specialization
