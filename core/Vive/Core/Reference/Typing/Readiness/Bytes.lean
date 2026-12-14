-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Host
import Vive.Core.Reference.FrameOccupancy.Ready.Bytes

/-! Source operands for a borrowed byte descriptor, including the
    optional series arguments of a window, have the expected layout. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (Fact ByteOperands SeriesOperands compares layout)

theorem lend_inputs (types : HasOperands g (.lend dst src extent elem)) (reads : Reads g f (.lend dst src extent elem)) :
    ByteOperands (row g f) (.lend dst src extent elem) := by
  have shape := types.1
  have refs := sources reads
  operand_facts at refs
  simp only [ByteOperands,refs]
  refine ⟨rfl,?_,?_⟩
  · rintro rfl
    rw [Ty.elementLoan_slice shape]
    exact .inr rfl
  · intro buffer
    cases extent <;> try contradiction
    rw [(Ty.elementLoan_buffer shape).1]
    exact .inr rfl

theorem loan_inputs (types : HasOperands g (.restore root view n elem edit))
    (reads : Reads g f (.restore root view n elem edit)) :
    ByteOperands (row g f) (.restore root view n elem edit) := by
  have shape := types.1
  simp only [ByteOperands]
  obtain ⟨_,window,plain⟩ := Ty.elementLoan_spec shape.1
  have rootLive : Holds f root true := by
    cases edit
    · exact (reads.2.1 (.read,root) List.mem_cons_self).1
    · exact (reads.2.1 (.write,root) List.mem_cons_self).1
  have viewLive : Holds f view true := (reads.2.1 (.read,view) (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have shared : n = .slice → edit = false := by
    intro eq
    cases edit
    · rfl
    exact ((Ty.elementLoan_exclusive shape.1 shape.2.symm).2 eq).elim
  refine ⟨?_,plain,shared,?_⟩
  · simp [live_fact rootLive,live_fact viewLive,window_layout window,plain,Fact.present,data_fits]
  · intro buffer
    cases n <;> try contradiction
    simp [live_fact rootLive,(Ty.elementLoan_buffer shape.1).1,layout,data_fits]

theorem equal_views (types : HasOperands g (.equalViews d i j)) (reads : Reads g f (.equalViews d i j)) :
    ByteOperands (row g f) (.equalViews d i j) := by
  have refs := sources reads
  operand_facts at refs
  rcases types.1.2 with ⟨left, right⟩ | ⟨left, right⟩
  · left
    simp only [refs, octet_layout left, octet_layout right]
    exact ⟨data_fits, data_fits⟩
  · right
    unfold FrameOccupancy.Composition.integerSlice
    rw [refs.1, refs.2, right]
    unfold Ty.isIntegerSlice at left
    split at left <;> try contradiction
    rw [‹g.ty i = .slice _›]
    exact ⟨left,left⟩

theorem series_inputs (types : HasOperands g (.openWindow w)) (reads : Reads g f (.openWindow w)) :
    ByteOperands (row g f) (.openWindow w) := by
  have byte := Ty.byteWindow_parent types.1.2.2
  have refs := sources reads
  have args := wordArgs types reads rfl
  obtain ⟨dst, src, first, n, series⟩ := w
  cases series <;> operand_facts at refs args <;>
    simp [Option.mapM, StateT.run_bind, StateT.run_pure, recordArg_run, -List.mem_append, List.forall_mem_append,
      word_registers] at refs args
  all_goals
    change (g.ty src).octetCarrier.isByteView = true at byte
    have source := refs .address src (.inl ⟨rfl, rfl⟩) rfl
    dsimp only [ByteOperands]
    simp [SeriesOperands, source, octet_layout byte, data_fits, args]

end Vive.Core.Reference.Typed
