-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Typed
import ViveProofs.Renderer.Words.Progress

/-!
# Physical inputs at word operations between IEEE steps

The actual typing annotations at a reached point supply each operand
of a mixed worker's word formula or comparison. A successful write
produces a word in the declared destination. Each control transition
preserves the physical frame at the context of the chosen successor.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference Reference.Machine
open ScalarC.Workers (Formula)
open FrameOccupancy.Composition (WordOperand Shaped)
open Arithmetic (AtPhysicalFrame AtFrame)
open Typed

variable {q : CheckedProc} {f : Formula} {pc : Nat} {slots : Slots}

theorem width (here : AtPhysicalFrame p root notes ⟨q, pc, slots⟩) : slots.size = q.decl.slots.length := by
  obtain ⟨_, _, _, st⟩ := here
  simpa [Typing.env] using st.size.trans st.width

theorem jump (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q, pc, slots⟩)
    (site : q.code[pc]? = some (.jump dest)) : AtPhysicalFrame p root notes ⟨q, dest, slots⟩ := by
  obtain ⟨path, point, named, live⟩ := here
  obtain ⟨_, _, _, other, known, _, ins, found, _, _, flows⟩ := Typing.reachable_typed typed path
  cases Option.some.inj (known.symm.trans named)
  cases Option.some.inj (found.symm.trans site)
  obtain ⟨_, next, last, fit, _⟩ := flows _ _ .jump
  exact ⟨.next path site .jump, next, last, live.weaken fit⟩

private theorem operands (types : Typing.HasOperands g (f.source dst)) (reads : Typing.Reads g held (f.source dst)) :
    ∀ arg ∈ f.args, WordOperand (row g held) arg := by
  have words := wordArgs types reads (by cases f <;> rfl)
  apply word_args_list.mp
  cases f <;> simp only [Formula.source, Formula.args] at * <;> operand_facts at words ⊢ <;> simpa [word_registers, List.forall_mem_append] using words

private theorem update (types : Typing.HasOperands g (f.source dst)) (st : Realizes g held slots) (n : UInt64) :
    Realizes g (Typing.result g held (f.source dst) true) (slots.set! dst (some (.word n))) := by
  have kind : g.ty dst = .word := by cases f <;> exact types.1
  have value : Shaped g.records (FrameOccupancy.Composition.layout g.records (g.ty dst)) (.word n) := by rw [kind]; exact .word
  cases f <;> simp only [Formula.source] <;> reduce_writes
  all_goals exact st.write (Typing.writeState_occupied ..) value

theorem readable (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q, pc, slots⟩)
    (site : q.code[pc]? = some (.step (f.source dst) yes no)) : Words.Readable slots f := by
  obtain ⟨_,st,types,reads,_⟩ := AtFrame.instruction typed here site Realizes.weaken
  exact fun arg h => ((st.retire (f.source dst)).facts (args:=#[])).word (operands types reads arg h)

theorem assignment (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q, pc, slots⟩)
    (site : q.code[pc]? = some (.step (f.source dst) yes no)) :
    ∃ n, Words.value slots f = .ok n ∧ AtPhysicalFrame p root notes ⟨q, yes, slots.set! dst (some (.word n))⟩ := by
  obtain ⟨_, st, types, reads, flow⟩ := AtFrame.instruction typed here site Realizes.weaken
  have current := st.retire (f.source dst)
  obtain ⟨n, value⟩ := Words.formula_reads_of (fun arg h => (current.facts (args := #[])).word (operands types reads arg h))
  exact ⟨n, value, flow .success (update types current n)⟩

theorem comparison (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q, pc, slots⟩)
    (site : q.code[pc]? = some (.step (.cmp c x y) yes no)) :
    ∃ u v, readArg slots x = .ok u ∧ readArg slots y = .ok v ∧
      AtPhysicalFrame p root notes ⟨q, if c.eval u v then yes else no, slots⟩ := by
  obtain ⟨s, st, types, reads, flow⟩ := AtFrame.instruction typed here site Realizes.weaken
  have words := wordArgs types reads rfl
  operand_facts at words
  have current := st.retire (.cmp c x y)
  have seen := current.facts (args := #[])
  obtain ⟨u, left⟩ := seen.word words.2
  obtain ⟨v, right⟩ := seen.word words.1
  refine ⟨u, v, left, right, ?_⟩
  by_cases pass : c.eval u v
  · rw [if_pos pass]
    apply flow .success
    simp only [Typing.advance]
    reduce_writes
    exact current
  · rw [if_neg pass]
    apply flow (.refusal (by obtain ⟨_, vacancy⟩ := s; cases vacancy <;> rfl))
    exact current

end ViveProofs.Renderer.Floating.Flow
