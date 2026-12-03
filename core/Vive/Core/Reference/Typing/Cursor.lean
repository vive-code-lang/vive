-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Simple

/-! Opening, walking and closing a compaction cursor keeps the
    representation of its retained and pending elements. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact Shaped compact compact_sound)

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

theorem Realizes.cursor (st : Realizes g f s) (types : HasOperands g op) (reads : Reads g f op)
    (ran : runOp policy s m op = .ok out) (pass : out.ok) (kind : cursorOp op) :
    Realizes g (result g f op true) out.slots := by
  by_cases move : cursorMove op
  case neg =>
    obtain ⟨_,known,view⟩ := st.derive_walk types reads kind move
    exact view.realizes (positive (compact_sound (st.facts (args := #[])) ran known).next pass)
  case pos =>
    have shape := types.1
    cases op <;> try contradiction
    all_goals reduce_writes; simp only [Shape] at shape
    case' compactOpen d i start => skip
    case' compactClose d i => skip
    all_goals
      obtain ⟨what, target⟩ := shape
      split at what <;> try contradiction
      rename_i elem buffer
      rw [buffer] at target
      have cur := (Option.some.inj target).symm
    case compactOpen =>
      obtain ⟨⟨cap,xs⟩, read, next⟩ := Result.bind_ok ran
      obtain ⟨_, held, contents⟩ := Result.bind_ok read
      have src := (st.slot i).typed _ (FrameOccupancy.Composition.source_slot held)
      rw [buffer] at src
      cases src with
      | buffer items =>
        cases contents
        obtain ⟨n, _, done⟩ := Result.bind_ok next
        dsimp only at done
        split at done <;> cases done
        · contradiction
        apply (st.clear i).write (writeState_occupied _ _ _)
        rw [cur]
        exact .cursor (by simpa [Compaction.startAt_contents] using items)
    case compactClose =>
      obtain ⟨⟨cap,c⟩,read,next⟩ := Result.bind_ok ran
      obtain ⟨_,held,contents⟩ := Result.bind_ok read
      have src := (st.slot i).typed _ (FrameOccupancy.Composition.source_slot held)
      rw [cur] at src
      cases src with
      | cursor items =>
        cases contents
        dsimp only at next
        split at next <;> cases next <;> try contradiction
        rename_i xs closed
        have eq : xs.toList = c.contents := by
          unfold Compaction.close at closed
          split at closed <;> cases closed
          simp [Compaction.finish]
        apply (st.clear i).write (writeState_occupied _ _ _)
        rw [buffer]
        exact .buffer (by simpa [← eq] using items)

end Vive.Core.Reference.Typed
