-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple

/-! Opening, walking and closing a compaction cursor keeps the
    representation of its retained and pending elements. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact compact compact_sound compact_open compact_close)

variable {resources : Resources}

def cursorOp (op : Op) := op matches .compactOpen .. | .compactClose .. | .compactNext .. |
  .compactNextBack .. | .compactKeep .. | .compactLast ..

theorem cursor_distinct {g : Env} (type_ : g.ty i = .compact (g.ty d)) : i ≠ d := by
  rintro rfl
  have size := congrArg sizeOf type_
  simp at size

def cursorMove (op : Op) := op matches .compactOpen .. | .compactClose ..

theorem Realizes.derive_walk (st : Realizes g f s) (types : HasOperands g op) (reads : Reads g f op)
    (kind : cursorOp op) (walk : ¬cursorMove op) :
    Derived g (result g f op true) (compact g.records (row g f) op) := by
  have shape := types.1
  have refs := sources reads
  cases op <;> try contradiction
  all_goals
    operand_facts at refs
    reduce_writes
    simp only [Shape] at shape
  case compactNext i d | compactNextBack i d =>
    have vacant := vacant_fact (g := g) (show Holds f d false from reads.2.2.2)
    have plain : Ownership.disposable g.records (row g f)[d]! := by rw [vacant]; rfl
    have eq : (row g f)[i]! = .data (.cursor (g.ty d)) := by rw [refs, shape]; rfl
    simp [compact, eq, cursor_distinct shape, plain]
    exact (st.describes.write (stored_kind _))
  case compactKeep i d =>
    have eq : (row g f)[i]! = .data (.cursor (g.ty d)) := by rw [refs.2, shape]; rfl
    simp [compact, eq, cursor_distinct shape, refs.1, data_fits]
    exact (st.describes.clear d)
  case compactLast d i =>
    obtain ⟨what, target⟩ := shape
    split at what <;> try contradiction
    rename_i elem type_
    rw [type_] at target
    have want : g.ty d = .ref elem := (Option.some.inj target).symm
    have bounds := types.2.1
    operand_facts at bounds
    have plain : Ownership.disposable g.records (row g f)[d]! :=
      row_disposable (by rw [st.width]; exact bounds.2) (by rw [want]; rfl)
    simp [compact, refs, type_, layout, plain]
    exact st.describes.write (by rw [want]; rfl)

theorem Realizes.cursor_step (st : Realizes g f s) (types : HasOperands g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (kind : cursorOp op) : Transfer g f s m op out := by
  have seen := st.facts (args := #[])
  by_cases move : cursorMove op
  case neg =>
    obtain ⟨_,known,view⟩ := st.derive_walk types reads kind move
    exact ⟨_,view,(compact_sound seen ran known).under And.right⟩
  case pos =>
    have shape := types.1
    have refs := sources reads
    cases op <;> try contradiction
    case' compactOpen d i _ => skip
    case' compactClose d i => skip
    all_goals
      obtain ⟨what,target⟩ := shape
      split at what <;> try contradiction
      rename_i elem buffer
      rw [buffer] at target
      have cur := (Option.some.inj target).symm
      have ne : i ≠ d := by rintro rfl; rw [buffer] at cur; contradiction
      operand_facts at refs
    case compactOpen =>
      have src : (row g f)[i]! = .data (.buffer elem) := by rw [refs,buffer]; rfl
      have done := compact_open seen src ne ran
      refine ⟨_,?_,done.under (fun ok => ok.1 d (by operand_facts at ⊢))⟩
      reduce_writes
      exact (st.describes.clear i).write (by rw [cur];rfl)
    case compactClose =>
      have src : (row g f)[i]! = .data (.cursor elem) := by rw [refs,cur]; rfl
      have done := compact_close seen src ne ran
      refine ⟨_,?_,done.under (fun ok => ok.1 d (by operand_facts at ⊢))⟩
      reduce_writes
      exact (st.describes.clear i).write (by rw [buffer];rfl)

end Vive.Core.Reference.Typed
