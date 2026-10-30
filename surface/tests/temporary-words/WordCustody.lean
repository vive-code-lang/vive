/- Independent Core review by Mogball; Apache-2.0 WITH LLVM-exception.
   Actual Core primitive lemmas, not a Surface-emitter or native-refinement proof. -/
import Vive.Values.Reference.Primitive

namespace TemporaryWordReview
open Vive.Values Vive.Values.Reference

/-- Slots after keeping the selected word in its continuation and vacating its call actual. -/
def finish (slots : Slots) (src dst : Nat) (word : UInt64) : Slots :=
  (slots.set! dst (some (.word word))).set! src none

theorem run_copy_drop (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (src dst : Nat) (word : UInt64) (distinct : dst ≠ src)
    (selected : slots[src]? = some (some (.word word))) :
    (do let copied ← runOp policy slots mem (.set dst (.reg src))
        runOp policy copied.slots copied.mem (.drop src)) =
      .ok ⟨true, finish slots src dst word, mem⟩ := by
  have afterCopy : (slots.set! dst (some (.word word)))[src]? = some (some (.word word)) := by
    simpa [Array.set!_eq_setIfInBounds, distinct] using selected
  have read : readArg slots (.reg src) = .ok word := by
    simp [readArg, liveAt, selected, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have after : liveAt (slots.set! dst (some (.word word))) src = .ok (.word word) := by
    unfold liveAt
    rw [afterCopy]
    rfl
  simp only [runOp, read, Bind.bind, Except.bind, Pure.pure, Except.pure, after]
  simp [finish, release]

theorem resulting_frame (slots : Slots) (src dst : Nat) (word : UInt64)
    (distinct : dst ≠ src) (src_in : src < slots.size) (dst_in : dst < slots.size) :
    (finish slots src dst word)[src]? = some none ∧
    (finish slots src dst word)[dst]? = some (some (.word word)) ∧
    ∀ i, i ≠ src → i ≠ dst → (finish slots src dst word)[i]? = slots[i]? := by
  refine ⟨?_, ?_, ?_⟩
  · simp [finish, Array.set!_eq_setIfInBounds, src_in]
  · simp [finish, Array.set!_eq_setIfInBounds, distinct.symm, dst_in]
  · intro i atSrc atDst
    simp [finish, Array.set!_eq_setIfInBounds, atSrc.symm, atDst.symm]

/-- A checked emitter writes its snapshot into an existing scalar, never over an owner.
With both touched slots known to be scalar, every nonword stays in exactly its slot. -/
theorem preserves_nonwords (slots : Slots) (src dst : Nat) (word old : UInt64)
    (distinct : dst ≠ src)
    (source : slots[src]? = some (some (.word word)))
    (destination : slots[dst]? = some (some (.word old)))
    (i : Nat) (v : Value) (nonword : ∀ n, v ≠ .word n) :
    (finish slots src dst word)[i]? = some (some v) ↔ slots[i]? = some (some v) := by
  obtain ⟨src_in, _⟩ := Array.getElem?_eq_some_iff.mp source
  obtain ⟨dst_in, _⟩ := Array.getElem?_eq_some_iff.mp destination
  obtain ⟨vacant, stored, unchanged⟩ := resulting_frame slots src dst word distinct src_in dst_in
  by_cases from_src : i = src
  · subst i
    rw [vacant, source]
    simp [Ne.symm (nonword word)]
  by_cases to_dst : i = dst
  · subst i
    rw [stored, destination]
    simp [Ne.symm (nonword word), Ne.symm (nonword old)]
  · rw [unchanged i from_src to_dst]

#print axioms preserves_nonwords
#print axioms run_copy_drop
#print axioms resulting_frame
end TemporaryWordReview
