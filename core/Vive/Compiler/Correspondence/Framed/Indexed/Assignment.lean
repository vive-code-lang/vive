-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Publications
import Vive.Compiler.Correspondence.Framed.Indexed.Stages

/-! The active assignment’s destination and evaluation history
    at each visit of a selected worker. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Actual Reached Projected)

variable {initial slots : Slots}

theorem Body.Properties.assignment_at {b : Body src ctx graph q} (checked : b.Properties)
    (plan : readProgram src q.decl.origin = .ok prog) (size : initial.size = q.decl.slots.length)
    (visit : Actual graph q policy initial pc slots events) :
    ∃ i, Reached (Frame.Expansion.source b) q i pc ∧ Projected (Frame.Expansion.source b) q policy initial i slots events ∧
      ∀ store ∈ prog.stores.toList, ∃ a, Indexed.Prepared store (Frame.Expansion.source b) q a ∧
        Indexed.Views.Certified store (Frame.Expansion.source b) q a ∧
        (Capture.lookup b.script store.rhsReady = .ok i →
          ∃ seen, Indexed.Staged a (Frame.Expansion.source b) q policy initial slots events seen) := by
  obtain ⟨i,here,past⟩ := b.ordered.project size visit
  refine ⟨i,here,past,?_⟩
  intro w mem
  obtain ⟨a,good,code,_⟩ := checked.stores prog plan _ mem
  refine ⟨a,good,code,?_⟩
  intro at_
  have pos := Except.ok.inj (at_.symm.trans good.2.2.1)
  subst i
  exact good.staged size past

/-- The child adapter receives the named window and the operands
    of this store. Its row editor is checked against the same path. -/
theorem Body.Properties.child_assignment {b : Body src ctx graph q} (checked : b.Properties)
    (plan : readProgram src q.decl.origin = .ok prog) (mem : w ∈ prog.stores.toList)
    (child : w.kind = "mutslice") :
    ∃ a, Indexed.Prepared w (Frame.Expansion.source b) q a ∧
      Indexed.Edits.Child.Valid w (Frame.Expansion.source b) q a := by
  obtain ⟨a,ready,_,_,_,bounded⟩ := checked.stores prog plan w mem
  exact ⟨a,ready,bounded child⟩

end Vive.Compiler.Correspondence.Framed
