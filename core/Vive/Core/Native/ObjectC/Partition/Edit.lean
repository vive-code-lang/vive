-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Image

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

open C.Objects.Locals (memberBytes)
variable {root : Nat} {ctx : Scope} {row : Layout} {dst : Nat} {s : Slots} {c : Cells}

private theorem updated (st : Match ctx base m s c) (hidden : dst ∈ suffix ctx) (none_ : s[root]?.join = none) :
    Match ctx base m (s.set! dst val) (c.set! root data) := by
  refine ⟨by simp [st.width],by simp [st.size],st.fits,?_⟩
  intro i v loc get
  have bound := (inSuffix.mp hidden).1
  have ne : dst ≠ i := by omega
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne] at get
  have other : root ≠ i := by
    intro e
    subst i
    rw [get] at none_
    cases none_
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne other]
  exact st.has loc get

/-- A single emitted member assignment replaces its bytes in the C
    parent. Each other field still represents its logical slot. -/
theorem assign (st : Match ctx base m s c) (prev : Ready ctx (some row) s c) (site : ((.scalar t,off),dst) ∈ (parts row.shape).zip row.slots)
    (leaf : Machine.Leaf t value raw) :
    let logical := s.set! dst (some value)
    ∃ new, memberBytes c row.owner off (ObjectShape.scalar t).layout.size raw = some new ∧
      let cells := c.set! row.owner (some (.inline new))
      Match ctx base m logical cells ∧ Ready ctx (some row) logical cells := by
  obtain ⟨ok,none_,original,vals,at_,size,packed,slot⟩ := prev.2 row rfl
  obtain ⟨i,child,dst_⟩ := paired.mp site
  have used := List.mem_of_getElem? dst_
  have hidden := ok.hidden _ used
  have len : row.owner < c.size := st.size.symm ▸ ok.visible
  obtain ⟨room,edit⟩ := image ok.2.2.1 packed size child leaf
  let width := (ObjectShape.scalar t).layout.size
  let result := C.Objects.memcpy (C.Objects.encode width raw) original 0 off width
  refine ⟨result,by simp [memberBytes,at_,room,guard,result,width],updated st hidden none_,?_,?_⟩
  · intro j hi other
    have ne : dst ≠ j := fun e => other (e ▸ used)
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne]
    exact prev.1 j hi other
  · intro part eq
    cases Option.some.inj eq
    have fresh := slot.updated (v := value) dst_ ok.2.2.2.2.1
    refine ⟨ok,?_,result,_,by simp [len],by simpa [result] using size,edit.image,fresh⟩
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (ok.other hidden).symm]
    exact none_

end Vive.Core.Native.ObjectC.Partition
