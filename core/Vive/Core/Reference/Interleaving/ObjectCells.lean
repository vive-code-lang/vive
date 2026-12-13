-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Frame
import Vive.Core.Reference.Interleaving.Objects
import Vive.Core.Reference.FrameOccupancy.Objects
import Vive.Core.Reference.ObjectCodec.Scalar

namespace Vive.Core.Reference.Interleaving
open FrameOccupancy.Composition

/-- Both ordinary windows and fields of a selected element change
    the visible descriptor while keeping the enclosing byte region. -/
inductive Projection (word : Arg → Prop) : Op → Nat → Nat → Nat → Nat → Prop where
  | window (start : word x) (count : word y) :
      Projection word (.object (.view d i x y shape)) d i shape.parentStride shape.childStride
  | field (index : word x) (room : pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size) :
      Projection word (.object (.project d i x pr)) d i pr.parent.layout.size pr.layout.size

theorem Projection.run (proj : Projection word op d i parent child) (ready : ∀ {x}, word x → ∃ n, readArg s x = .ok n)
    (src : max 1 width = parent) (dst : 1 ≤ child) (read : readByteView s i = .ok v) :
    let run := runOp policy s m op
    run = .ok ⟨false,s,m⟩ ∨ ∃ w, run = .ok ⟨true,s.set! d (some (.byteView w)),m⟩ ∧
      ByteOrigin.Within (extent width v) (extent child w) ∧ (Coordinate.ofOp op).valid v.start (extent child w) := by
  simp only [extent,src,Nat.max_eq_right dst]
  cases proj with
  | window start count =>
    obtain ⟨_,lo⟩ := ready start
    obtain ⟨_,len⟩ := ready count
    exact Objects.opening read lo len
  | field index room =>
    obtain ⟨_,idx⟩ := ready index
    exact Objects.projecting read idx room

private def Scalar.asLayout : Scalar → Layout
  | .word => .word
  | .octet => .octet

private theorem Scalar.layoutOf (typed : Scalar.ofType t = some k) : k.asLayout = layout rs t := by
  cases t <;> cases typed <;> try rfl
  simp only [FrameOccupancy.Composition.layout,Layout.integer,Scalar.integer]
  split <;> rfl

private theorem Scalar.typed {k : Scalar} : k.accepts v ↔ Shaped rs k.asLayout v := by
  constructor
  · intro accepted
    cases k <;> cases v <;> first | contradiction | constructor
  · intro model
    cases k <;> cases model <;> exact True.intro

private theorem Values.typed {ts : List Ty} (types : ts.mapM Scalar.ofType = some ks) :
    Entry.Values ks vs ↔ Shaped rs (.product ts) (.record vs) := by
  induction ts generalizing ks vs with
  | nil =>
    cases types
    constructor
    · intro data; cases data; exact .product rfl (by simp)
    · rintro ⟨length,_⟩
      cases vs <;> first | contradiction | exact .nil
  | cons t ts ih =>
    rw [List.mapM_cons] at types
    obtain ⟨k,head,more⟩ := Option.bind_eq_some.mp types
    obtain ⟨rest,tail,done⟩ := Option.bind_eq_some.mp more
    cases done
    have item (x : Value) : k.accepts x ↔ Shaped rs (layout rs t) x := by rw [←Scalar.layoutOf head, Scalar.typed]
    constructor
    · intro data
      cases data with
      | cons first rest =>
        cases (ih tail).mp rest with
        | product length items =>
          refine .product (by simp [length]) ?_
          intro _ _ hit
          rcases List.mem_cons.mp hit with eq | hit
          · cases eq; exact (item _).mp first
          · exact items _ _ hit
    · intro model
      cases model with
      | product length items =>
        cases vs with
        | nil => contradiction
        | cons v vs =>
          refine .cons ((item v).mpr (items _ _ (.head _))) ((ih tail).mpr ?_)
          exact .product (by simpa using length) (fun _ _ hit => items _ _ (.tail _ hit))

private def dataCell? : Layout → Option Cell
  | .word => some (.scalar .word)
  | .octet => some (.scalar .octet)
  | .product ts => (ts.mapM Scalar.ofType).map .product
  | _ => none

private theorem recognized {l : Layout} (found : dataCell? l = some c) :
    c.holds args value ↔ ∃ v, value = some v ∧ Shaped rs l v := by
  cases l <;> simp [dataCell?] at found
  case word | octet =>
    cases found
    simp only [Cell.holds,Scalar.typed (rs := rs),Scalar.asLayout]
  case product ts =>
    obtain ⟨ks,shapes,rfl⟩ := found
    constructor
    · rintro ⟨vs,loc,proof⟩
      exact ⟨.record vs,loc,(Values.typed shapes).mp proof⟩
    · rintro ⟨v,loc,proof⟩
      cases v <;> try contradiction
      exact ⟨_,loc,(Values.typed shapes).mpr proof⟩

/-- A worker can compute on scalars and unpack or edit a flat record.
    Other objects keep a decode witness until they are stored or dropped. -/
def Cell.item (shape : ObjectShape) (kind : Layout) :=
  (dataCell? kind).getD (.decoded shape)

theorem readItem (typed : ObjectShape.describes rs obj ty) (read : readObject obj data off = some v) :
    (Cell.item obj (layout rs ty)).holds args (some v) := by
  unfold Cell.item
  cases found : dataCell? (layout rs ty)
  · exact ⟨_,rfl,_,_,read⟩
  · exact (recognized found).mpr ⟨_,rfl,readObject_typed typed read⟩

private theorem stored (typed : ObjectShape.describes rs obj ty) (item : (Cell.item obj (layout rs ty)).holds args value) :
    ∃ v, value = some v ∧ Shaped rs (layout rs ty) v := by
  unfold Cell.item at item
  cases found : dataCell? (layout rs ty) <;> rw [found] at item
  · obtain ⟨_,here,_,_,read⟩ := item
    exact ⟨_,here,readObject_typed typed read⟩
  · exact (recognized found).mp item

private theorem writeRan (read : readByteView s dst = .ok parent) (at_ : readArg s idx = .ok position)
    (load : liveAt s src = .ok value) :
    ∃ ok n, runOp policy s mem (.object (.write dst idx src shape)) = .ok ⟨ok,s,n⟩ := by
  simp only [runOp,objectOp,read,at_,load,bind,Except.bind]
  split <;> exact ⟨_,_,rfl⟩

theorem writeItem (read : readByteView s dst = .ok parent) (at_ : readArg s idx = .ok position)
    (good : ObjectShape.describes rs shape ty) (fit : Objects.fits rs shape (layout rs ty))
    (item : (Cell.item shape (layout rs ty)).holds args s[src]!) :
    ∃ ok n, runOp policy s mem (.object (.write dst idx src shape)) = .ok ⟨ok,s,n⟩ ∧
      Confined (covers (extent shape.layout.size parent)) mem n := by
  obtain ⟨v,held,typed⟩ := stored good item
  obtain ⟨ok,n,ran⟩ := writeRan (policy := policy) (mem := mem) (shape := shape) read at_ (liveAt_iff.mpr held)
  obtain ⟨_,same,only⟩ := Objects.written ran fit (fun _ got => Option.some.inj (held.symm.trans got) ▸ typed)
  cases Except.ok.inj (same.symm.trans read)
  have room := Objects.scaled (.refl parent) (max 1 shape.layout.size) shape.layout.size (by omega) (by omega)
  exact ⟨ok,n,ran,only.weaken fun _ _ hit => hit.inside room⟩

private theorem releaseMapped (xs : List α) {f : α → Option Value} (found : xs.mapM f = some items)
    (passive : ∀ x v, f x = some v → ∀ m, Reference.release v m = m) : Reference.release (.record items) m = m := by
  rw [Reference.release.eq_def]
  induction xs generalizing items with
  | nil => cases found; rfl
  | cons a tail ih =>
    rw [List.mapM_cons] at found
    obtain ⟨v,item,more⟩ := Option.bind_eq_some.mp found
    obtain ⟨vs,items,done⟩ := Option.bind_eq_some.mp more
    cases done
    simp only [List.foldr_cons,passive a v item]
    exact ih items

theorem decodedPassive (read : readObject shape data off = some v) (m : Memory) : Reference.release v m = m := by
  cases shape with
  | scalar t =>
    rw [ObjectCodec.read_scalar] at read
    obtain ⟨_,value,_⟩ := ObjectCodec.canonical read
    cases value <;> simp [Reference.release,integerValue] <;> split <;> simp [Reference.release]
  | array n e =>
    rw [readObject.eq_def] at read
    dsimp only at read
    obtain ⟨_,children,done⟩ := Option.bind_eq_some.mp read
    cases done
    exact releaseMapped _ children (fun _ _ h => decodedPassive h)
  | product a fs =>
    rw [readObject.eq_def] at read
    dsimp only at read
    obtain ⟨_,children,done⟩ := Option.bind_eq_some.mp read
    cases done
    exact releaseMapped _ children (fun (f,_) _ h => decodedPassive h)
termination_by sizeOf shape
decreasing_by
  · simp_all; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp_all; omega

end Vive.Core.Reference.Interleaving
