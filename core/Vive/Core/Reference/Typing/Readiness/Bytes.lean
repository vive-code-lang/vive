-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Collections
import Vive.Core.Reference.FrameOccupancy.Ready.Bytes

/-! Source operands for a borrowed byte descriptor, including the
    optional series arguments of a window, have the expected layout. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Fact ByteOperands SeriesOperands lends returnsLoan compares layout)

theorem lend_inputs (types : HasOperands g (.lendOctets v src)) (reads : Reads g f (.lendOctets v src)) :
    ByteOperands (row g f) (.lendOctets v src) := by
  have refs := sources reads
  operand_facts at refs
  have kind := types.1
  simp only [Shape, Ty.lendsOctets] at kind
  unfold ByteOperands lends
  split at kind <;> try contradiction
  all_goals
    rename_i from_ loan
    simp [refs, from_, Fact.kind, layout]

theorem loan_inputs (types : HasOperands g (.returnOctets v root edit)) (reads : Reads g f (.returnOctets v root edit)) :
    ByteOperands (row g f) (.returnOctets v root edit) := by
  have loan : Holds f v true := (reads.2.1 (.read, v) (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have ty := byte_layout (rs := g.records) (byte_of_lends types.1.1)
  have lender_ := live_fact (g := g) (lender_live reads)
  simp only [ByteOperands, returnsLoan, live_fact loan, ty, lender_, Fact.present]
  refine ⟨data_fits, trivial, ?_⟩
  intro mutable
  cases mutable
  rw [mutable_lender types.1]
  rfl

theorem equal_views (types : HasOperands g (.equalViews d i j)) (reads : Reads g f (.equalViews d i j)) :
    ByteOperands (row g f) (.equalViews d i j) := by
  have refs := sources reads
  operand_facts at refs
  rcases types.1.2 with ⟨left, right⟩ | ⟨left, right⟩
  · left
    simp only [refs, byte_layout left, byte_layout right]
    exact ⟨data_fits, data_fits⟩
  · right
    unfold FrameOccupancy.Composition.wordSlice
    rw [refs.1, refs.2, left, right]
    exact ⟨rfl,rfl⟩

theorem series_inputs (types : HasOperands g (.openWindow w)) (reads : Reads g f (.openWindow w)) :
    ByteOperands (row g f) (.openWindow w) := by
  have byte : (g.ty w.source).isByteView := by
    have view := types.1.2.1
    have allows := types.1.2.2
    cases ty : g.ty w.dst <;> rw [ty] at view allows <;> try contradiction
    · exact allows
    · cases source_ : g.ty w.source <;> rw [source_] at allows <;> first | rfl | contradiction
  have refs := sources reads
  have args := wordArgs types reads rfl
  obtain ⟨dst, src, first, n, series⟩ := w
  cases series <;> operand_facts at refs args <;>
    simp [Option.mapM, StateT.run_bind, StateT.run_pure, recordArg_run, -List.mem_append, List.forall_mem_append,
      word_registers] at refs args
  all_goals
    change (g.ty src).isByteView = true at byte
    have source := refs .address src (.inl ⟨rfl, rfl⟩) rfl
    simp [ByteOperands, SeriesOperands, source, byte_layout byte, data_fits, args]

end Vive.Core.Reference.Typed
