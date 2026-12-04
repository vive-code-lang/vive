-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Copy

namespace Vive.Core.Native.ObjectC.Locals
open Reference Reference.ObjectCodec
open C.Objects.Locals (Piece blank)
open Machine (Match Packed Scope)
variable {s : Slots} {t : ObjectShape} {ctx : Scope}

/-- Every member assignment has a value of exactly the width
    selected by the C declaration and carries its logical leaves. -/
private theorem bytes (st : Match ctx base m s c) (loc : liveAt s i = .ok v) (shape : ctx.kind i = target t) :
    ∃ data, (piece ((t,k),i)).data c = some data ∧ data.size = t.layout.size ∧ Packed data t 0 v := by
  have vis := Machine.Scope.named shape (by unfold target; cases stage t <;> intro e <;> cases e)
  obtain ⟨_,hit,h⟩ := st.live vis loc
  rw [shape] at h
  cases sel : stage t <;> simp only [target,sel,Option.map_none,Option.map_some',Option.getD_some,Option.getD_none] at h
  case none =>
    cases h with
    | packed width img =>
      exact ⟨_,by simp [piece,Piece.data,hit,sel],width,img⟩
  case some stored =>
    cases t <;> try contradiction
    rename_i ty
    cases h with
    | @number _ raw _ value norm =>
      let width := (ObjectShape.scalar ty).layout.size
      refine ⟨C.Objects.encode width raw,by simp [piece,Piece.data,hit,sel,width],by simp [C.Objects.encode,width],?_⟩
      have leaf : Machine.Leaf ty v raw := ⟨value,by intro k h; cases sel.symm.trans h; exact norm⟩
      refine .scalar leaf ?_
      intro j bound
      rw [Nat.zero_add]
      exact C.Objects.buffer_byte bound

def Items (s : Slots) (xs : List Nat) (vs : List Value) :=
  xs.length = vs.length ∧ ∀ (i j : Nat), xs[i]? = some j → ∃ v, vs[i]? = some v ∧ liveAt s j = .ok v

theorem Items.all {xs : List Nat} (h : xs.mapM (liveAt s) = .ok vs) : Items s xs vs := by
  induction xs generalizing vs with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons j js ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,hit,rest⟩ := Result.bind_ok h
    obtain ⟨vals,more,done⟩ := Result.bind_ok rest
    cases done
    obtain ⟨width,items⟩ := ih more
    refine ⟨by simp [width],?_⟩
    rintro (_|i) k pos
    · cases pos; exact ⟨_,rfl,hit⟩
    · exact items _ _ pos

theorem Items.repeated (h : liveAt s i = .ok v) : Items s (List.replicate n i) (List.replicate n v) := by
  refine ⟨by simp,?_⟩
  intro j k hit
  have bound : j < n := by simpa using (List.getElem?_eq_some_iff.mp hit).1
  simp [bound] at hit
  exact ⟨v,by simp [bound],hit ▸ h⟩

theorem Construction.resulting (form : Construction ctx dst xs width ps)
    (input : Items s xs vs) (st : Match ctx base m s c) :
    ∃ data, C.Objects.Locals.assemble c ps (blank width) = some data ∧
      Machine.Holds ctx.alignments base m (ctx.kind dst) (.record vs) (.inline data) := by
  obtain ⟨many,align,_,size,arity,parts_,sep,shapes⟩ := form.form
  have prepared : C.Objects.Locals.ready c (blank width).size ps := by
    intro p hp
    rw [←parts_] at hp
    obtain ⟨⟨⟨ty,shift⟩,slot⟩,mem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,_,place⟩ := paired.mp mem
    obtain ⟨_,_,read⟩ := input.2 _ _ place
    obtain ⟨kind_,fit⟩ := shapes _ mem
    obtain ⟨data,get,extent,_⟩ := bytes (k := shift) st read kind_
    exact ⟨by simpa [piece,blank] using fit,data,get,by simp [piece,extent]⟩
  obtain ⟨data,done,cap,stored⟩ := C.Objects.Locals.assembled prepared sep
  refine ⟨data,done,?_⟩
  rw [form.result]
  have width_ : data.size = form.shape.layout.size := by simpa [blank,size] using cap
  refine .packed width_ (.fields many (input.1.symm.trans arity.symm) ?_)
  intro ty shift value member
  obtain ⟨j,part,at_⟩ := paired.mp member
  have j_ : j < xs.length := by rw [←arity]; exact (List.getElem?_eq_some_iff.mp part).1
  let i := xs[j]
  have slot : xs[j]? = some i := getElem?_pos xs j j_
  obtain ⟨_,got,live⟩ := input.2 j _ slot
  cases got.symm.trans at_
  have row : ((ty,shift),i) ∈ (parts form.shape).zip xs := paired.mpr ⟨j,part,slot⟩
  obtain ⟨b,placed,_,leaf⟩ := bytes (k := shift) st live (shapes _ row).1
  have picked : piece ((ty,shift),i) ∈ ps := parts_ ▸ List.mem_map_of_mem row
  apply leaf.move (aligned_part align (List.mem_of_getElem? part))
  intro k belongs x old
  have bound : k < ty.layout.size := by simpa using belongs.inside.2
  rw [Nat.zero_add] at old ⊢
  exact (stored _ picked b placed k bound).trans old

end Vive.Core.Native.ObjectC.Locals
