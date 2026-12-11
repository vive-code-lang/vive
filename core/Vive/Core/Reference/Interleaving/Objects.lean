-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Backing
import Vive.Core.Reference.FrameOccupancy.Facts

namespace Vive.Core.Reference.Interleaving.Objects
open FrameOccupancy.Composition

/-- Check the layout actually stored in the instruction, including the
    extent of each product member and the arity of nested arrays. -/
def fits (rs : List Record) (shape : ObjectShape) (ty : Layout) : Bool :=
  match shape, ty with
  | .scalar t,k => layout rs t == k
  | .array _ elem,.product ts =>
    ts.length * elem.layout.size ≤ shape.layout.size && ts.all (fun t => fits rs elem (layout rs t))
  | .product _ fields,.product ts =>
    ((fields.attach.zip shape.layout.offsets).zip ts).all fun ((field,off),t) =>
      off + field.val.layout.size ≤ shape.layout.size && fits rs field.val (layout rs t)
  | _,_ => false
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem field.property
    simp; omega

private theorem fold (xs : List α) (data : ByteArray) (f : ByteArray → α → ByteArray) (i : Nat)
    (same : ∀ x ∈ xs, ∀ a, (f a x).data[i]? = a.data[i]?) : (xs.foldl f data).data[i]? = data.data[i]? := by
  induction xs generalizing data with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons,ih _ (fun x h => same x (.tail _ h)),same head (.head _)]

private theorem scalar (xs : List Nat) (bs : ByteArray) (off pos : Nat) (f : Nat → UInt8)
    (apart : ∀ i ∈ xs, off + i ≠ pos) :
    (forIn xs bs (fun i a => pure (.yield (a.set! (off + i) (f i)))) : Id ByteArray).data[pos]? = bs.data[pos]? := by
  induction xs generalizing bs with
  | nil => rfl
  | cons i tail ih =>
    rw [List.forIn_cons]
    change (forIn tail (bs.set! (off+i) (f i)) _ : Id ByteArray).data[pos]? = _
    rw [ih _ (fun j h => apart j (.tail _ h))]
    simp [ByteArray.set!,Array.set!_eq_setIfInBounds,apart i (.head _)]

private theorem member {left : List α} {right : List β} {i : Nat}
    (a : left[i]? = some x) (b : right[i]? = some y) : (x,y) ∈ left.zip right := by
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨r,rfl⟩ := List.getElem?_eq_some_iff.mp b
  have pair := List.getElem_mem (l := left.zip right) (show i < (left.zip right).length by simp only [List.length_zip]; omega)
  rwa [List.getElem_zip] at pair

/-- Bytes occupied by scalar members at their declared offsets. Product
    alignment gaps and trailing padding have no member. -/
inductive MemberByte (pos : Nat) : ObjectShape → Nat → Prop where
  | scalar (lo : off ≤ pos) (hi : pos < off + (ObjectShape.scalar t).layout.size) :
      MemberByte pos (.scalar t) off
  | item (room : (i+1)*e.layout.size ≤ (ObjectShape.array n e).layout.size)
      (hit : MemberByte pos e (off+i*e.layout.size)) : MemberByte pos (.array n e) off
  | field {fs : List ObjectShape} {f : {x // x ∈ fs}} (member : (f,shift) ∈ fs.attach.zip (ObjectShape.product a fs).layout.offsets)
      (room : shift+f.val.layout.size ≤ (ObjectShape.product a fs).layout.size)
      (hit : MemberByte pos f.val (off+shift)) : MemberByte pos (.product a fs) off

theorem MemberByte.inside (hit : MemberByte pos obj off) : off ≤ pos ∧ pos < off+obj.layout.size := by
  induction hit with
  | scalar lo hi => exact ⟨lo,hi⟩
  | item room _ ih => simp only [Nat.add_mul,Nat.one_mul] at room; omega
  | field _ room _ ih => omega

theorem untouched {obj : ObjectShape} (typed : Shaped rs ty item) (size : fits rs obj ty)
    (data : ByteArray) (off pos : Nat) (apart : ¬MemberByte pos obj off) :
    (writeObject obj data off item).data[pos]? = data.data[pos]? := by
  rw [writeObject.eq_def]
  split
  · rename_i count elem items
    rw [fits.eq_def] at size
    cases ty <;> try contradiction
    rename_i ts
    cases typed with
    | product arity fields =>
      obtain ⟨length,each⟩ := Bool.and_eq_true_iff.mp size
      apply fold
      rintro ⟨v,i⟩ inList bs
      have hit := List.mem_zipIdx_iff_getElem?.mp inList
      have valid : i < ts.length := arity.symm ▸ (List.getElem?_eq_some_iff.mp hit).1
      have spec := List.all_eq_true.mp each ts[i] (List.getElem_mem valid)
      refine untouched (fields _ v (member (getElem?_pos ts i valid) hit)) spec bs _ pos ?_
      have limit := Nat.mul_le_mul_right elem.layout.size valid
      have top := of_decide_eq_true length
      intro byte
      exact apart (.item (Nat.le_trans limit top) byte)
  · rename_i align fs items
    rw [fits.eq_def] at size
    cases ty <;> try contradiction
    rename_i ts
    cases typed with
    | product arity fields =>
      apply fold
      rintro ⟨⟨field,shift⟩,v⟩ inList bs
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp inList
      obtain ⟨valid,pair⟩ := List.getElem?_eq_some_iff.mp hit
      have key : i < ts.length := by rw [arity]; rw [List.length_zip] at valid; omega
      rw [List.getElem_zip,Prod.mk.injEq] at pair
      have x := List.getElem?_eq_some_iff.mpr ⟨_,pair.1⟩
      have y := List.getElem?_eq_some_iff.mpr ⟨_,pair.2⟩
      have t := getElem?_pos ts i key
      obtain ⟨room,fit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp size _ (member x t))
      have top : shift + field.val.layout.size ≤ (ObjectShape.product align fs).layout.size := of_decide_eq_true room
      dsimp only at fit
      exact untouched (fields _ v (member t y)) fit bs (off+shift) pos
        (fun byte => apart (.field (List.mem_of_getElem? x) top byte))
  · dsimp only [Id.run,bind,pure]
    rw [Std.Range.forIn_eq_forIn_range']
    apply scalar
    intro i known
    simp [List.mem_range'] at known
    intro hit
    cases obj
    case scalar t => exact apart (.scalar (by omega) (by omega))
    all_goals
      rw [fits.eq_def] at size
      cases ty <;> try contradiction
      cases typed
      solve_by_elim
termination_by sizeOf obj
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem field.property
    simp_all; omega

theorem outside {obj : ObjectShape} (typed : Shaped rs ty item) (size : fits rs obj ty)
    (data : ByteArray) (off pos : Nat) (apart : pos < off ∨ off + obj.layout.size ≤ pos) :
    (writeObject obj data off item).data[pos]? = data.data[pos]? :=
  untouched typed size data off pos (fun hit => by have := hit.inside; omega)

def scale (v : ByteView) (width : Nat) := {v with length := v.length * width}

@[simp] theorem bytes (v : ByteView) : scale v 1 = v := by simp [scale]

theorem scaled (h : ByteOrigin.Within v w) (a b : Nat) (pos : 0 < a) (bound : b ≤ a) :
    ByteOrigin.Within (scale v a) (scale w b) := by
  refine ⟨h.region, h.lower, ?_⟩
  have lower := h.lower
  have upper := h.upper
  change w.start + w.length * b ≤ v.start + v.length * a
  have limit := Nat.mul_le_mul_left w.length bound
  cases a with
  | zero => contradiction
  | succ n =>
    have scaled := Nat.mul_le_mul_right n (show w.length ≤ v.length by omega)
    simp only [Nat.mul_succ] at limit ⊢
    omega

theorem narrowed {width : Nat} (part : ByteOrigin.Within outer v) (address : covers (scale v width) r pos) :
    covers (scale outer width) r pos := by
  cases width with
  | zero => simp [covers,scale] at address; omega
  | succ n => exact covers.inside (scaled part _ _ (Nat.succ_pos n) (Nat.le_refl _)) address

theorem refused_immutable (view : readByteView s dst = .ok v)
    (read : readArg s index = .ok i) (immutable : ¬v.external) :
    runOp policy s mem (.object (.write dst index src shape)) = .ok ⟨false,s,mem⟩ := by
  simp [runOp,objectOp,view,read,immutable,bind,Except.bind,pure,Except.pure]

theorem write_external (raw : runOp policy s mem (.object (.write dst index src shape)) = .ok out)
    (success : out.ok) : ∃ v, readByteView s dst = .ok v ∧ v.external := by
  obtain ⟨v,view,next⟩ := Result.bind_ok raw
  obtain ⟨_,read,_⟩ := Result.bind_ok next
  by_cases external : v.external
  · exact ⟨v,view,external⟩
  rw [refused_immutable view read external] at raw
  cases raw; contradiction

theorem written (raw : runOp policy s mem (.object (.write dst index src shape)) = .ok out)
    (fit : fits rs shape ty) (typed : ∀ v, s[src]! = some v → Shaped rs ty v) :
    ∃ v, readByteView s dst = .ok v ∧ Confined (covers (scale v shape.layout.size)) mem out.mem := by
  obtain ⟨parent,read,next⟩ := Result.bind_ok raw
  obtain ⟨i,_,done⟩ := Result.bind_ok next
  refine ⟨parent,read,?_⟩
  dsimp only at done
  split at done
  · cases done; exact .refl
  rename_i room
  have within : i.toNat < parent.length ∧ parent.external := by simpa using room
  simp only [pure_bind] at done
  obtain ⟨x,live,finish⟩ := Result.bind_ok done
  cases finish
  apply replaceRegion (scale parent shape.layout.size) (Backing.object_extent _ _ _ _)
  intro pos miss
  apply outside (typed _ (source_slot live)) fit
  have bound := Nat.mul_le_mul_right shape.layout.size (show i.toNat+1 ≤ parent.length by omega)
  simp only [Nat.succ_mul] at bound
  unfold covers scale at miss
  simp only [true_and] at miss
  omega

theorem observed (raw : runOp policy s mem (.object op) = .ok out)
    (issued : (Operation.object op).lend? = none) (retired : (Operation.object op).restore? = none)
    (noWrite : ∀ d i src shape, op ≠ .write d i src shape) : out.mem = mem := by
  suffices h : Result.Ensures (fun o : Effect => o.mem = mem) (objectOp s mem op) from
    (by unfold Result.Ensures at h; exact h _ raw)
  cases op <;> try contradiction
  case write => exact (noWrite _ _ _ _ rfl).elim
  all_goals
    simp only [objectOp]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | rfl
      | split

theorem openedRange {opening : ObjectShape.Opening} (raw : runOp policy s mem (.object (.view dst src start count opening)) = .ok out) :
    out.slots = s ∨ ∃ p v, readByteView s src = .ok p ∧ out.slots = s.set! dst (some (.byteView v)) ∧
      v.region = p.region ∧ p.start ≤ v.start ∧ v.start+v.length*opening.childStride ≤ p.start+p.length*opening.parentStride := by
  obtain ⟨p,read,next⟩ := Result.bind_ok raw
  obtain ⟨first,_,next⟩ := Result.bind_ok next
  obtain ⟨n,_,done⟩ := Result.bind_ok next
  dsimp only at done
  split at done
  · rename_i typed
    split at done
    · cases done; exact .inl rfl
    cases done
    have room := Nat.mul_le_mul_right opening.layout.size
      (show first.toNat + n.toNat ≤ p.length by omega)
    rw [Nat.add_mul] at room
    refine .inr ⟨p,_,read,rfl,rfl,?_,?_⟩
    · dsimp only; split <;> omega
    · have extent : (if opening.mode == .toBytes then n.toNat * opening.layout.size else n.toNat) *
          opening.childStride = n.toNat * opening.layout.size := by
        unfold ObjectShape.Opening.childStride
        split <;> simp
      simp only [extent,ObjectShape.Opening.parentStride,typed,if_true]
      split <;> omega
  rename_i bytes
  have stride : opening.childStride = opening.layout.size := by
    obtain ⟨_,m⟩ := opening
    cases m <;> first | rfl | contradiction
  simp only [stride,ObjectShape.Opening.parentStride,bytes,Bool.false_eq_true,if_false,Nat.mul_one]
  split at done
  · rename_i child formed
    split at done
    · cases done; exact .inl rfl
    cases done
    have extent : child.length = n.toNat * opening.layout.size := by
      unfold ByteView.window at formed
      split at formed <;> cases formed; rfl
    obtain ⟨region,lower,upper⟩ := ByteView.window_within formed
    exact .inr ⟨p,_,read,rfl,region,lower,by dsimp only; omega⟩
  · cases done; exact .inl rfl

theorem opened {opening : ObjectShape.Opening} (raw : runOp policy s mem (.object (.view dst src start count opening)) = .ok out) :
    out.slots = s ∨ ∃ p v, readByteView s src = .ok p ∧ out.slots = s.set! dst (some (.byteView v)) ∧
      ∀ r i, covers (scale v opening.childStride) r i → covers (scale p opening.parentStride) r i := by
  rcases openedRange raw with same | ⟨p,v,view,write,region,lower,upper⟩
  · exact .inl same
  · exact .inr ⟨p,v,view,write,fun _ _ hit => covers.inside (x := scale v opening.childStride) ⟨region,lower,upper⟩ hit⟩

theorem projectedRange (raw : runOp policy s mem (.object (.project dst src index pr)) = .ok out)
    (room : pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size) :
    out.slots = s ∨ ∃ p v, readByteView s src = .ok p ∧ out.slots = s.set! dst (some (.byteView v)) ∧
      v.region = p.region ∧ p.start ≤ v.start ∧ v.start + v.length * pr.layout.size ≤ p.start + p.length * pr.parent.layout.size := by
  obtain ⟨p,read,next⟩ := Result.bind_ok raw
  obtain ⟨idx,_,done⟩ := Result.bind_ok next
  dsimp only at done
  split at done
  · cases done; exact .inl rfl
  have bound := Nat.mul_le_mul_right pr.parent.layout.size (show idx.toNat + 1 ≤ p.length by omega)
  split at done <;> cases done
  · exact .inl rfl
  · simp only [Nat.add_mul,Nat.one_mul] at bound
    exact .inr ⟨p,_,read,rfl,rfl,by dsimp only; omega,by dsimp only; omega⟩

theorem projected (raw : runOp policy s mem (.object (.project dst src index pr)) = .ok out)
    (room : pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size) :
    out.slots = s ∨ ∃ p v, readByteView s src = .ok p ∧ out.slots = s.set! dst (some (.byteView v)) ∧
      ∀ r i, covers (scale v pr.layout.size) r i → covers (scale p pr.parent.layout.size) r i := by
  rcases projectedRange raw room with same | ⟨p,v,view,write,region,lower,upper⟩
  · exact .inl same
  · exact .inr ⟨p,v,view,write,fun _ _ hit => covers.inside (x := scale v pr.layout.size) ⟨region,lower,upper⟩ hit⟩

end Vive.Core.Reference.Interleaving.Objects
