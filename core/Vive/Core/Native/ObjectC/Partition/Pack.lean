-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Members
import Vive.Core.Native.ObjectC.Machine.Supply

namespace Vive.Core.Native.ObjectC.Partition
open Reference Reference.ObjectCodec
open Machine (Scope Match Cells Packed)

variable {ctx : Scope} {s : Slots} {c : Cells} {p : Layout}

def split (s : Slots) (l : Layout) (vs : List Value) := place (s.set! l.owner none) l.slots vs
def join (s : Slots) (l : Layout) (vs : List Value) := (close s l.slots).set! l.owner (some (.record vs))

theorem valid.visible (h : valid ctx p) : p.owner < ctx.vars.length := Scope.named h.1

theorem valid.hidden (h : valid ctx p) (i : Nat) (part : i ∈ p.slots) : i ∈ suffix ctx :=
  inSuffix.mpr (h.2.2.2.2.2.1 i part)

theorem valid.apart (h : valid ctx p) (inside : i < ctx.vars.length) : i ∉ p.slots :=
  fun used => Nat.not_le.mpr inside (inSuffix.mp (h.hidden i used)).1

theorem valid.other (h : valid ctx p) (extra : i ∈ suffix ctx) : p.owner ≠ i :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h.visible (inSuffix.mp extra).1)

theorem unpack (st : Match ctx base m s c) (prev : Ready ctx none s c)
    (form : valid ctx p) (read : liveAt s p.owner = .ok (.record vs)) :
    Match ctx base m (split s p vs) c ∧ Ready ctx (some p) (split s p vs) c := by
  obtain ⟨data,slot,size,packed⟩ := st.aggregate form.1 read
  have len : vs.length = (parts p.shape).length := by
    generalize h : p.shape = t at packed ⊢
    cases packed with
    | fields _ len _ => exact len
    | scalar h _ => cases h.1
  have bound : p.owner < s.size := st.width.symm ▸ Nat.lt_of_lt_of_le form.visible st.fits
  let before := st.clear p.owner
  refine ⟨⟨by simp [split,st.width],st.size,st.fits,?_⟩,?_,?_⟩
  · intro i v visible hit
    rw [split,away vs (form.apart visible)] at hit
    exact before.has visible hit
  · intro i hi no
    change i ∉ p.slots at no
    rw [split,away vs no,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (form.other hi)]
    exact prev.1 i hi (by simp)
  · intro row eq
    cases Option.some.inj eq
    refine ⟨form,?_,data,vs,slot,size,packed,?_⟩
    · rw [split,away vs (form.apart form.visible)]
      simp [bound]
    · apply placed form.2.2.2.2.1 (form.2.2.2.1.symm.trans len.symm)
      intro i mem
      simpa [st.width] using (inSuffix.mp (form.hidden i mem)).2

theorem pack (st : Match ctx base m s c) (prev : Ready ctx (some p) s c) (read : p.slots.mapM (liveAt s) = .ok vs) :
    Match ctx base m (join s p vs) c ∧ Ready ctx none (join s p vs) c := by
  obtain ⟨form,_,data,vals,slot,size,packed,same⟩ := prev.2 p rfl
  cases Except.ok.inj (same.read.symm.trans read)
  have stored : Machine.Holds ctx.alignments base m (ctx.kind p.owner) (.record vs) (.inline data) := by
    rw [form.1]
    exact .packed size packed
  have ready := (st.retire p.slots).updated form.visible stored
  have kept : c.set! p.owner (some (.inline data)) = c := by
    obtain ⟨bound,val⟩ := Array.getElem?_eq_some_iff.mp slot
    simp [←val,Array.setIfInBounds,bound]
  rw [kept] at ready
  refine ⟨ready,?_,by simp⟩
  intro i hi _
  rw [join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (form.other hi)]
  apply missing
  by_cases used : i ∈ p.slots
  · exact .inl used
  · exact .inr (prev.1 i hi used)

end Vive.Core.Native.ObjectC.Partition
