import Vive.Memory
import Vive.Values.Reference.Operations

namespace Vive.Values.ExclusiveSlices
open Vive.Memory Reference

/-- The word subtraction in the split wrapper yields the two spans of the
    checked heap model, including a cut at either endpoint. -/
theorem split_spans (root : Nat) {cut size : UInt64} (valid : cut ≤ size) :
    (⟨root,0,size.toNat⟩ : Span).split? cut.toNat =
      some (⟨root,0,cut.toNat⟩,⟨root,cut.toNat,(size-cut).toNat⟩) := by
  have within := UInt64.le_iff_toNat_le.mp valid
  simp [Span.split?,within,UInt64.toNat_sub_of_le size cut valid]

/-- The scalar addition in a child exchange computes its backing index
    exactly, even when the backing length is the largest word. -/
theorem translated_index {first count i size : UInt64}
    (span : first.toNat + count.toNat ≤ size.toNat) (localIndex : i < count) :
    (first+i).toNat = first.toNat+i.toNat ∧ (first+i).toNat < size.toNat := by
  have inside := UInt64.lt_iff_toNat_lt.mp localIndex
  have bounded := UInt64.toNat_lt size
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Either ordering of accepted sibling indices names distinct resident cells. -/
theorem sibling_indices {cut size i j : UInt64} (valid : cut ≤ size)
    (left : i < cut) (right : j < size-cut) :
    i.toNat < (cut+j).toNat ∧ (cut+j).toNat < size.toNat := by
  have fits := UInt64.le_iff_toNat_le.mp valid
  have room : cut.toNat + (size-cut).toNat ≤ size.toNat := by
    rw [UInt64.toNat_sub_of_le size cut valid]
    omega
  obtain ⟨exactIndex,bound⟩ := translated_index room right
  have below := UInt64.lt_iff_toNat_lt.mp left
  omega

/-- With the span and local guards supplied by the lowering, the actual
    Reference buffer operation returns the resident, updates that one cell,
    and leaves the complete machine memory unchanged. -/
theorem exchange_resident {first count i size : UInt64}
    (span : first.toNat + count.toNat ≤ size.toNat) (localIndex : i < count)
    (root : liveAt slots buf = .ok (.buffer cap cells)) (length : cells.size = size.toNat)
    (incoming : liveAt slots elem = .ok item) :
    let pos := first.toNat + i.toNat
    have inBounds : pos < cells.size := by
      have := UInt64.lt_iff_toNat_lt.mp localIndex
      dsimp [pos]; omega
    runOp policy slots mem (.exchange buf (.lit (first+i)) elem) =
      .ok ⟨true, (slots.set! buf (some (.buffer cap (cells.set pos item)))).set! elem cells[pos], mem⟩ := by
  obtain ⟨exactIndex,bound⟩ := translated_index span localIndex
  dsimp only
  rw [exchange_buffer_at root (show readArg slots (.lit (first+i)) = .ok (first+i) from rfl) incoming]
  simp [IndexedBuffer.exchange,exactIndex,show first.toNat+i.toNat < cells.size by omega]

end Vive.Values.ExclusiveSlices
