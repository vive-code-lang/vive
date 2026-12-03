-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Projection

/-! A public argument names its root at the C boundary. A worker
addresses the same object by pointer. Relating these two views of
application storage identifies the exact descriptor the entry checked. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.C.Mapped
open Body (Space Projection Span view)

structure Shared (heap : Heap) (space : Space) (root : String) : Prop where
  integer : ∀ path n, space.member (heap.address (.object root)) path = some (.integer n) → heap.integer ⟨root,path⟩ = n
  data : ∀ path cell ptr, space.member (heap.address (.object root)) path = some cell → cell.data = some ptr →
    heap.pointer ⟨root,path⟩ = ptr

/-- The counted member that the body reads has the same pointer and
element count as the public loan. Its physical extent, computed at
the declared stride, is the exact number of bytes checked on entry. -/
theorem footprint {loans : Footprints} (same : Shared h m root) (sized : loans.Sized h) (ready : loans.Ready h)
    (mem_ : .capacity (.counted ⟨root,path⟩ ⟨root,count⟩) ∈ loans.limits)
    (field : (Projection.span text path (.counted count)).Content m (h.address (.object root)) x) :
    let buf := Buffer.counted ⟨root,path⟩ ⟨root,count⟩
    ∃ v : Span, (Projection.span text path (.counted count)).read m (h.address (.object root)) = some (view text v) ∧
      v.base = buf.base h ∧ (v.count.toNat : Int) = buf.length h ∧
      (buf.bytes h).toNat = v.count.toNat * (buf.width h).toNat := by
  have loaded := field.exact
  cases field with
  | span obj ptr len =>
    cases len with
    | count n =>
      have address := same.data _ _ _ obj ptr
      have count_ := same.integer _ _ n
      refine ⟨_,loaded,address.symm,count_.symm,?_⟩
      rw [Buffer.exact_bytes (sized.1 _ mem_) (ready _ mem_)]
      simp [Buffer.extent,Buffer.length,count_]

end ViveProofs.ABI.Mapped.Bodies
