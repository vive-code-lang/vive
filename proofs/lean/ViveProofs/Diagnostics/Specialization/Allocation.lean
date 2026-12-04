-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Specialization.Decode
import ViveProofs.Diagnostics.Sites.Issued

/-! Source fault spelling through field placement, lifetime insertion and slot allocation. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open Sites

private theorem transfer (slots : Array Slot) (loc : String) (op : Op) :
    raw (Fields.transfer slots loc op).2 ≠ ["fault"] := by
  simp only [raw,Fields.transfer,Fields.line,Line.words,Vive.Source.Instruction.words]
  split <;> simp

private theorem release (made : Loans.Release plan site item) : raw item.2 ≠ ["fault"] := by
  cases made <;> simp [raw,Loans.endLine,Loans.returnLine,Line.words,Vive.Source.Instruction.words]
  unfold Check.LoanLiveness.restoreName
  split <;> simp

private theorem moved (shape : FaultOrCall ins) : FaultOrCall (action ins) := by
  cases shape with
  | fault => exact .fault
  | call inv => exact .call inv

private theorem original (shape : FaultOrCall (action ins)) : FaultOrCall ins := by
  cases ins
  all_goals cases shape
  all_goals first | exact .fault | exact .call (by assumption)

private theorem assigned (r : ReadMap) (shape : FaultOrCall ins) : FaultOrCall (r.instruction ins) := by
  cases shape with
  | fault => exact .fault
  | call inv =>
    cases inv
    exact .call .call

private theorem place {s : Path o} (h : s.fromField i item) (words : raw item.2 = ["fault"]) : FaultOrCall item.1 := by
  cases h with
  | parameter op _ eq => rw [eq] at words; exact (transfer _ _ _ words).elim
  | instruction pc ins row input found _ written =>
    rcases written with rfl|⟨op,rfl⟩
    · exact moved (decoded s input found words)
    · exact (transfer _ _ _ words).elim

private theorem seen (route : Route s idx item) (words : raw item.2 = ["fault"]) : FaultOrCall item.1 := by
  cases route with
  | placed h => exact place h words
  | lifetime _ _ _ _ _ _ _ _ _ h => exact (release h words).elim

/-- The reifier copies the words before an explicit edge on ordinary
    operations. At a site where those words are exactly `fault`, every
    admitted instruction is a fault or an already typed invocation. -/
theorem allocated {o : Admission.Origin} {i : Nat} (check_ : o.Produces p concrete excluded g)
    (mem : q ∈ g.procs) (op : q.code[i]? = some ins) (read : q.decl.body[i]? = some row)
    (words : raw row = ["fault"]) : FaultOrCall ins := by
  obtain ⟨s,frame,prior,line,_,at_,from_,r,same⟩ := issued check_ mem op
  cases Option.some.inj (at_.symm.trans read)
  cases same
  exact assigned r (original (seen from_ words))

end ViveProofs.Diagnostics.Specialization
