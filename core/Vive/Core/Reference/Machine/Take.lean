-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine
import Vive.Core.Reference.Primitive

namespace Vive.Core.Reference.Machine

/-- At a checked take instruction the physical element count decides the next
    branch. An empty batch leaves the frame and memory untouched apart from
    the program counter. -/
theorem take_at (f : Frame) (stack : List Continuation)
    (atTake : f.proc.code[f.pc]? = some (.step (.take buf elem) yes no))
    (held : liveAt f.slots buf = .ok (.buffer cap cells)) :
    advance p policy f stack mem =
      match cells.back? with
      | some v =>
        let updated := (f.slots.set! buf (some (.buffer cap cells.pop))).set! elem (some v)
        .ok (.next {f with pc := yes, slots := updated} stack mem)
      | none => .ok (.next {f with pc := no} stack mem) := by
  cases last : cells.back? <;>
    simp [advance, atTake, take_buffer held, last, bind, Except.bind, pure, Except.pure]

/-- A real machine step on a singleton batch transfers the original item
    to the vacant destination and leaves the owning buffer empty. -/
theorem take_singleton (f : Frame) (stack : List Continuation)
    (atTake : f.proc.code[f.pc]? = some (.step (.take buf elem) yes no))
    (atBuf : f.slots[buf]? = some (some (.buffer cap #[item])))
    (atDst : f.slots[elem]? = some none) (apart : buf ≠ elem) :
    ∃ next : Frame, advance p policy f stack mem = .ok (.next next stack mem) ∧
      next.pc = yes ∧ liveAt next.slots buf = .ok (.buffer cap #[]) ∧
      liveAt next.slots elem = .ok item := by
  let slots := (f.slots.set! buf (some (.buffer cap #[]))).set! elem (some item)
  refine ⟨{f with pc := yes, slots}, ?_, rfl, ?_, ?_⟩
  · have held : liveAt f.slots buf = .ok (.buffer cap #[item]) := by simp [liveAt, atBuf]
    simpa [slots] using (take_at (p := p) (policy := policy) (mem := mem) f stack atTake held)
  · obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp atBuf
    simp [slots, liveAt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne apart.symm,
      Array.getElem?_setIfInBounds_self, inside]
  · obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp atDst
    simp [slots, liveAt, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, inside]

end Vive.Core.Reference.Machine
