-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Invocations
import Vive.Core.Check.CallTyping.Elaborated
import ViveProofs.Diagnostics.Preparation
import ViveProofs.Diagnostics.SourceRows.Introduced

/-! Temporary word initializers belong to the declaration. Byte literals modify only selected operands. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Elaboration

def Ready (d : Proc) (b : Builder) (holds : Line → Prop := Source d) :=
  All holds b.before ∧ All holds b.lines ∧ All holds b.initializers ∧ CallsOnly b.calls

theorem Ready.entryLoans (r : Ready d b holds) : Ready d (b.entryLoans frame) holds := by
  simp only [Ready,Builder.entryLoans]
  split
  · simp only [All.empty,true_and,All.append]
    exact ⟨r.2.1,⟨r.2.2.1,r.1⟩,r.2.2.2⟩
  · exact r

theorem All.extract (h : All holds lines) : All holds (lines.extract lo hi) := by
  intro x mem
  obtain ⟨_,_,rfl⟩ := Array.mem_extract_iff_getElem.mp mem
  exact h _ (Array.getElem_mem _)

theorem Ready.schedule (h : Ready d b holds) : Ready d (b.schedule d xs n).1 holds := by
  apply Builder.schedule_inv (fun b _ => Ready d b holds) h
  intro b xs pc h
  simp only [Builder.reissue]
  obtain ⟨before,rows,init,calls⟩ := h
  simp only [Ready,All.append]
  refine ⟨before,⟨⟨rows.extract,fun x hx => init x (Array.mem_filter.mp hx).1⟩,rows.extract⟩,init,fun pc op hit => ?_⟩
  obtain ⟨i,_,ok⟩ := (CallTyping.shiftCalls_lookup ..).mp hit
  exact calls i op ok

theorem Ready.addLine (ready : Ready d b holds) (origin : holds line) : Ready d (b.addLine line) holds := by
  simp only [Ready,Builder.addLine,All.empty,All.push,All.append,true_and]
  exact ⟨⟨⟨ready.2.1,ready.1⟩,origin⟩,ready.2.2⟩

theorem Ready.places (ready : Ready d b holds) (prior : All holds fresh.before) :
    Ready d {b with toBuilder := fresh} holds := ⟨prior,ready.2⟩

theorem literalRows (use : Accepts holds d.location) (ready : Ready d b holds) (ok : b.literal d site token = .ok output) : Ready d output.1 holds := by
  unfold Builder.literal at ok
  repeat' first
    | (cases Except.ok.inj ok
       first
         | exact ready
         | exact ⟨ready.1,ready.2.1,All.push.mpr
             ⟨ready.2.2.1,use _ rfl (by simp [introduced,Line.words,Vive.Source.Instruction.words])⟩,ready.2.2.2⟩)
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction

theorem literal (ready : Ready d b) (ok : b.literal d site token = .ok output) : Ready d output.1 :=
  literalRows (header d) ready ok

private theorem byte_index (member : i ∈ byteLiteralOperands site) : 0 < i := by
  unfold byteLiteralOperands at member
  have hits := (List.mem_filter.mp member).1
  split at hits <;> simp at hits <;> omega

private theorem edit (line : Line) (pos : 0 < i) (name : String) :
    Follows line {line with content := line.words.set i name} := by
  apply Follows.edit
  intro eq
  have size := congrArg List.length eq
  simp only [List.length_set,List.length_singleton] at size
  rwa [List.set_eq_of_length_le (by omega)] at eq

def substitute (d : Proc) (line : Line) (i : Nat) (s : MProd Builder Line) :
    Result (ForInStep (MProd Builder Line)) := do
  let (builder,name) ← s.1.literal d line line.words[i]!
  return .yield ⟨builder,{s.2 with content := s.2.words.set i name}⟩

theorem literals (ready : Ready d b)
    (ok : forIn (byteLiteralOperands site) ⟨b,site⟩ (substitute d site) = .ok out) :
    Ready d out.1 ∧ Follows site out.2 := by
  exact loop (fun s => Ready d s.1 ∧ Follows site s.2) ok ⟨ready,.refl _⟩ (by
    rintro i selected ⟨b,line⟩ ⟨keep,prior⟩
    unfold Result.Ensures
    intro _ run
    obtain ⟨⟨b',name⟩,lookup,run⟩ := Result.bind_ok run
    cases Except.ok.inj run
    exact ⟨literal keep lookup,prior.trans (edit line (byte_index selected) name)⟩)

end ViveProofs.Diagnostics.SourceRows
