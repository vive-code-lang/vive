-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Decode
import ViveProofs.Diagnostics.Sites.Issued
import ViveProofs.Typing.Producer.Headers

/-! Keep the relation between a lexical key and its allocated operation across insertion and SSA. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Diagnostics.Sites
open Diagnostics.SourceRows (IsCall)
open Diagnostics.Specialization (raw)
variable {i : Nat} {line : Line} {o : Admission.Origin} {s : Path o}

private theorem text_action : RetainsText (action ins) ↔ RetainsText ins := by cases ins <;> rfl

private theorem original (r : ReadMap) (h : RetainsText (r.instruction ins)) : RetainsText ins := by
  cases ins <;> try trivial
  rename_i op y n
  obtain ⟨local_,normal⟩ := h
  cases op <;> try contradiction
  case call => exact (normal IsCall.call).elim
  all_goals exact ⟨rfl,fun call => by cases call⟩

private theorem assigned (r : ReadMap) (h : Plain ins) : Plain (r.instruction ins) := by
  cases ins <;> try rfl
  rename_i op y n
  cases op
  case' destination o | object o | host o | protocol o | bank o => cases o
  all_goals first | contradiction | rfl

private theorem transfer (slots : Array Slot) (loc : String) (op : Op) : Ground w (raw (Fields.line slots loc op)) := by
  apply Ground.plain
  simp only [raw,Fields.line,Line.words,Vive.Source.Instruction.words]
  split <;> simp [heads]

private theorem release (made : Loans.Release plan site item) : Ground w (raw item.2) := by
  apply Ground.plain
  cases made <;> simp [raw,Loans.endLine,Loans.returnLine,Line.words,Vive.Source.Instruction.words,heads]
  unfold LoanLiveness.restoreName
  split <;> simp

private theorem placed (from_ : s.fromField idx item) (copy : RetainsText item.1) :
    Ground (WordSlot s.resolver.input.slots) (raw item.2) := by
  cases from_ with
  | parameter op _ eq => rw [eq]; exact transfer _ _ _
  | instruction pc ins src hit row _ written =>
    rcases written with rfl|⟨op,rfl⟩
    · exact decoded hit row (text_action.mp copy)
    · exact transfer _ _ _

theorem routed (route : Route s idx item) (copy : RetainsText item.1) : Ground (WordSlot s.resolver.input.slots) (raw item.2) := by
  cases route with
  | placed h => exact placed h copy
  | lifetime _ _ _ _ _ _ _ _ _ h => exact release h

theorem localProc (ok : o.Produces src mode excluded p) (mem : q ∈ p.procs) (ins : q.code[i]? = some item) : Typing.body q := by
  have shape := ViveProofs.Typing.Producer.produced_code ok mem
  unfold ViveProofs.Typing.Producer.CodeShape at shape
  split at shape <;> try assumption
  have zero : q.code.size = 0 := by simpa [Array.isEmpty] using shape
  have size := (Array.getElem?_eq_some_iff.mp ins).1
  omega

theorem text (ok : o.Produces src mode excluded p) (mem : q ∈ p.procs) (ins : q.code[i]? = some item)
    (copy : RetainsText item) : Ground (Visible q.decl) (raw q.decl.body[i]!) := by
  obtain ⟨s,frame,_,line,_,row,route,r,map⟩ := issued ok mem ins
  have copied := original r (map.symm ▸ copy)
  have source := routed route (text_action.mpr copied)
  have eq : q.decl.body[i]! = line := by simp [getElem!_def,row]
  rw [eq]
  apply source.mono
  intro name word
  unfold Visible WordSlot
  rw [←visible frame (localProc ok mem ins)]
  exact word

def Ready (s : Path o) := ∀ line ∈ s.resolver.decl.body, Ground (WordAt s.resolver.operands) line.words

private theorem output (route : Route s idx (pair (.step op y n) line)) (rows : Ready s) : LocalOp op := by
  cases route with
  | placed h =>
    obtain new | ⟨j,_,_,site⟩ := Fields.Origin.operation h
    · obtain ⟨_,_,rfl | rfl⟩ := new <;> rfl
    obtain ⟨ln,row,_⟩ := (Diagnostics.Resolution.code_result _ s.resolved).2 _ _ site
    exact plain_iff.mp (grounded site row (rows _ (Array.mem_of_getElem? row)))
  | lifetime _ _ _ _ _ _ _ _ _ h =>
    cases h <;> try rfl
    unfold LoanLiveness.restore
    split <;> rfl

theorem allocated (ok : o.Produces src mode excluded p) (mem : q ∈ p.procs)
    (all : ∀ s : Path o, o.Frame q s.candidate → Ready s) : KeyLower.Keyless q := by
  intro i ins hit
  obtain ⟨s,frame,prior,ln,_,_,route,r,rfl⟩ := issued ok mem hit
  apply assigned
  cases prior <;> try rfl
  exact plain_iff.mpr (output route (all s frame))

end ViveProofs.Execution.Specialization
