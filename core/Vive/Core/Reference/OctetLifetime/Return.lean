-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Trim
import Vive.Core.Reference.ElementLoan

namespace Vive.Core.Reference.OctetLifetime
variable {m n : Memory} {s t : Store} {data : ByteArray} {v : ByteView} {i : Nat}

structure Reclaimed (m n : Memory) (r : ByteRegion) : Prop where
  stored : ∃ i, r = .stored i
  frame : n = {m with regions := n.regions,vacantRegions := n.vacantRegions}
  packed : (store n).Packed
  contents : ∀ i, (store n).read i = if .stored i = r then none else (store m).read i

/-- Retirement removes exactly the named region, including empty
    buffers. Every remaining occupied index retains its original bytes. -/
theorem returned_exact (init : (store m).Packed) (read : (store m).held v.region = some data)
    (loan : readByteView slots i = .ok v) (closed : ElementLoan.Closed slots m i src value n) : Reclaimed m n v.region := by
  obtain ⟨r,stored,found⟩ := Store.held_at read
  obtain ⟨_,lookup,retired⟩ := closed.retired
  cases Except.ok.inj (loan.symm.trans lookup)
  simp only [stored,ByteRegion.stored?,Option.elim] at retired
  subst n
  refine ⟨⟨r,stored⟩,rfl,init.retire (Store.inside found),?_⟩
  intro j
  simpa [stored] using Store.retire_read (store m) r j

theorem Reclaimed.expired (h : Reclaimed m n v.region) : ¬Interleaving.valid n v := by
  rintro valid
  obtain ⟨r,stored⟩ := h.stored
  obtain ⟨_,live,_⟩ := (valid_iff stored).mp valid
  simp [h.contents,stored] at live

end Vive.Core.Reference.OctetLifetime
