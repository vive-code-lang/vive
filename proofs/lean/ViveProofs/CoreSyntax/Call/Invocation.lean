-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Delimiter
import ViveProofs.CoreSyntax.Call.Print

/-! The first standalone question mark, else or arrow ends the actuals.
    The complete remaining suffix must spell one of the continuation
    forms. Rendering a structured invocation preserves its meaning. -/
namespace ViveProofs.CoreSyntax.Call
open Vive.Source
open Vive.Core.Check (Continuation)

theorem continuation_iff : Continuation.parse words = .ok edge ↔ words = edge.words := by
  constructor
  · intro h
    unfold Continuation.parse at h
    split at h <;> cases h <;> rfl
  · rintro rfl; cases edge <;> rfl

def Argument (w : String) := w ≠ "?" ∧ w ≠ "else" ∧ w ≠ "->"

private def keep (s : String) := s != "?" && s != "else" && s != "->"

private theorem keep_iff : keep w ↔ Argument w := by simp [keep,Argument,and_assoc]

private theorem cut (edge : Continuation) :
    words.span keep = (args,edge.words) ↔ words = args ++ edge.words ∧ ∀ x ∈ args, Argument x := by
  rw [cut_iff]
  constructor
  · exact fun h => ⟨h.source, fun x has => keep_iff.mp (h.items x has)⟩
  · rintro ⟨eq,inputs⟩
    refine ⟨eq,fun x has => keep_iff.mpr (inputs x has),?_⟩
    cases edge <;> simp [Continuation.words,keep]

def Invokes (ws : List String) (inv : Invocation) :=
  ∃ args, ws = "call" :: inv.target :: (args ++ inv.edge.words) ∧
    (∀ x ∈ args, Argument x) ∧ Binding args inv.binding

private theorem call_step (name : String) (rest : List String) :
    (Instruction.text ("call" :: name :: rest)).call? =
      (do let edge ← Continuation.parse (rest.span keep).2
          return some ⟨name,Call.parse (rest.span keep).1,edge⟩) := rfl

theorem call_iff : (Instruction.text words).call? = .ok (some inv) ↔ Invokes words inv := by
  constructor
  · intro read
    have src : ∃ name rest, words = "call" :: name :: rest := by
      unfold Instruction.call? at read
      split at read
      · contradiction
      · rename_i name rest eq
        exact ⟨name,rest,Instruction.text.inj eq⟩
      · cases read
    obtain ⟨name,rest,rfl⟩ := src
    rw [call_step] at read
    cases e : rest.span keep with
    | mk args suffix =>
      rw [e] at read
      cases c : Continuation.parse suffix with
      | error _ => simp [c, bind, Except.bind] at read
      | ok edge =>
        rw [c] at read
        cases read
        rw [continuation_iff.mp c] at e
        obtain ⟨rfl,ordinary⟩ := (cut edge).mp e
        exact ⟨args,rfl,ordinary,parse_iff.mp rfl⟩
  · rintro ⟨args,rfl,inputs,binding⟩
    rw [call_step, (cut inv.edge).mpr ⟨rfl,inputs⟩,continuation_iff.mpr rfl,parse_iff.mpr binding]
    rfl

theorem Invokes.print (h : Invokes words inv) : Invokes (Instruction.invoke inv).words inv := by
  obtain ⟨args,_,inputs,binding⟩ := h
  refine ⟨inv.binding.words,rfl,?_,binding.printable.binding⟩
  exact fun token mem => inputs token (binding.words mem)

theorem Invokes.reparse (h : Invokes words inv) :
    (Instruction.text (Instruction.invoke inv).words).call? = .ok (some inv) :=
  call_iff.mpr h.print

theorem Invokes.tokens (h : Invokes words inv) (mem : tok ∈ (Instruction.invoke inv).words) :
    tok ∈ words := by
  obtain ⟨args,rfl,_,binding⟩ := h
  simp only [Instruction.words,List.mem_cons,List.mem_append] at mem ⊢
  rcases mem with eq | eq | arg | edge
  · exact .inl eq
  · exact .inr (.inl eq)
  · exact .inr (.inr (.inl (binding.words arg)))
  · exact .inr (.inr (.inr edge))

end ViveProofs.CoreSyntax.Call
