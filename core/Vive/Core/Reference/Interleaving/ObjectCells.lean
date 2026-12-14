-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Frame
import Vive.Core.Reference.Interleaving.Objects
import Vive.Core.Reference.FrameOccupancy.Objects
import Vive.Core.Reference.ObjectCodec.LayoutPath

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
    Objects.Projected op d (max 1 width) (max 1 child) v s m (runOp policy s m op) := by
  rw [src,Nat.max_eq_right dst]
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
  | .fp p => .fp p

private theorem Scalar.layoutOf (typed : Scalar.ofType t = some k) : k.asLayout = layout rs t := by
  cases t <;> cases typed <;> try rfl
  simp only [FrameOccupancy.Composition.layout,Layout.integer,Scalar.integer]
  split <;> rfl

private theorem Scalar.typed {k : Scalar} : k.accepts v ↔ Shaped rs k.asLayout v := by
  constructor
  · intro accepted
    cases k <;> cases v <;> first | contradiction | constructor | cases accepted; constructor
  · intro model
    cases k <;> cases model <;> first | exact True.intro | rfl

namespace Entry

private theorem members (many : ObjectCodec.composite obj) :
    (Data.item obj).accepts v ↔ ∃ xs, v = .record xs ∧ xs.length = (ObjectCodec.parts obj).length ∧
      ∀ p ∈ (ObjectCodec.parts obj).zip xs, (Data.item p.1.1).accepts p.2 := by
  have children : (Data.item obj).parts = some ((ObjectCodec.parts obj).map (Data.item ·.1)) := by
    cases obj with
    | scalar => contradiction
    | array => simp [Data.item,Data.parts,ObjectCodec.parts,List.map_map,Function.comp_def,List.map_const']
    | product a fs =>
      have kinds : (ObjectCodec.parts (.product a fs)).map Prod.fst = fs :=
        List.map_fst_zip (Nat.le_of_eq (ObjectShape.product_offsets a fs).symm)
      change _ = some ((ObjectCodec.parts _).map (Data.item ∘ Prod.fst))
      simp [Data.item,Data.parts,←List.map_map,kinds]
  rw [Data.accepts_parts children]
  simp only [Members,List.length_map,List.zip_map_left,List.forall_mem_map,Prod.map,id_eq]

theorem Data.decoded (image : ObjectCodec.Form src obj off v) : (Data.item obj).accepts v := by
  induction image with
  | scalar atom _ =>
    simp only [item]
    cases known : Scalar.ofType _ with
    | none => exact .atom atom
    | some k =>
      refine .scalar ((Scalar.typed (rs := [])).mpr ?_)
      rw [Scalar.layoutOf (rs := []) known]
      exact atom_shaped atom
  | fields many size _ ih =>
    exact (members many).mpr ⟨_,rfl,size,fun _ hit => ih _ _ _ hit⟩

theorem Data.stored (ok : (Data.item obj).accepts v) (fit : representation rs obj k) : Shaped rs k v := by
  by_cases many : ObjectCodec.composite obj
  · obtain ⟨xs,rfl,size,items⟩ := (members many).mp ok
    refine parts_shaped many size ?_ fit
    intro f shift x pair t typ
    exact stored (items ((f,shift),x) pair) typ
  · cases obj <;> try contradiction
    rename_i t
    rw [representation] at fit
    rw [←beq_iff_eq.mp fit]
    cases known : Scalar.ofType t <;> simp only [item,known,Option.map,Option.getD] at ok
    · cases ok with
      | atom atom => exact atom_shaped atom
      | fields shape => contradiction
    · cases ok with
      | scalar cell => rw [←Scalar.layoutOf known]; exact Scalar.typed.mp cell
      | fields shape => contradiction
termination_by sizeOf obj
decreasing_by exact ObjectCodec.smaller (List.of_mem_zip pair).1

private def Data.child : Data → Nat → Option Data
  | .product fs, i => fs[i]?
  | .array n e, i => if i < n then some e else none
  | _, _ => none

private def Data.leaf : Data → List Nat → Option Scalar
  | .scalar k, [] => some k
  | _, [] => none
  | d, i :: rest => (d.child i).bind (Data.leaf · rest)

private theorem Data.leaf_shaped (ok : Data.accepts d v) (pick : d.leaf path = some k) : k.shaped path v := by
  induction path generalizing d v with
  | nil =>
    cases d <;> cases pick
    cases ok with
    | scalar hit => exact hit
    | fields shape => contradiction
  | cons i path ih =>
    rw [leaf] at pick
    obtain ⟨e,hit,more⟩ := Option.bind_eq_some.mp pick
    have kids : ∃ ks, d.parts = some ks ∧ ks[i]? = some e := by
      cases d <;> try contradiction
      · simp only [child] at hit
        split at hit <;> try contradiction
        exact ⟨_,rfl,by simp_all⟩
      · exact ⟨_,rfl,hit⟩
    obtain ⟨_,shape,slot⟩ := kids
    obtain ⟨xs,rfl,size,each⟩ := (Data.accepts_parts shape).mp ok
    have bound : i < xs.length := size ▸ (List.getElem?_eq_some_iff.mp slot).1
    have present := getElem?_pos xs i bound
    exact ⟨_,present,ih (each _ (ObjectCodec.paired.mpr ⟨i,slot,present⟩)) more⟩

@[inline] def Data.field (d : Data) (path : List Nat) := d.leaf path.reverse

theorem Data.project (valid : d.accepts x) (hit : Data.field d path = some k) : k.shaped path.reverse x :=
  Data.leaf_shaped valid hit

/-- Packing an array produces a record with one entry per element. -/
def Data.exposes : Data → Data → Bool
  | actual@(.product _), expected@(.array ..) => actual.parts == expected.parts
  | actual, expected => actual == expected

theorem Data.adapt {actual expected : Data} (ok : actual.exposes expected) (held : actual.accepts v) : expected.accepts v := by
  unfold exposes at ok
  split at ok
  · rw [Data.accepts_parts (d := .array ..) rfl]
    exact (Data.accepts_parts (beq_iff_eq.mp ok)).mp held
  · exact (beq_iff_eq.mp ok) ▸ held

theorem Data.fields {fs : Fields} {d : Data} (valid : d.accepts x)
    (paths : ∀ f ∈ fs, d.field f.1 = some f.2) : Fields.accepts fs x := by
  intro path k read
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp read
  exact Data.project valid (paths (path,k) (by simp))

end Entry

namespace Objects
open ObjectCodec (parts paired)
private theorem fits_of_aligned (h : representation rs obj k) (ok : ObjectCodec.aligned obj) :
    Objects.fits rs obj k := by
  rw [representation.eq_def] at h
  split at h <;> try contradiction
  · simpa [Objects.fits] using h
  · rename_i n elem ts
    obtain ⟨size,each⟩ := Bool.and_eq_true_iff.mp h
    rw [Objects.fits, ObjectShape.layout]
    refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
    · simp [ObjectShape.Layout.array,beq_iff_eq.mp size]
    · intro t hit
      exact fits_of_aligned (List.all_eq_true.mp each t hit) (by simpa only [ObjectCodec.aligned] using ok)
  · rename_i a fs ts
    simp only [Bool.and_eq_true] at h
    rw [Objects.fits]
    apply List.all_eq_true.mpr
    rintro ⟨⟨field,off⟩,t⟩ hit
    have child : (field.val,off) ∈ parts (.product a fs) := by
      rw [ObjectCodec.product_parts]
      exact List.mem_map.mpr ⟨(field,off),(List.of_mem_zip hit).1,rfl⟩
    have room := ((ObjectCodec.ordered_parts (ObjectCodec.aligned_ordered ok)).part child).2
    obtain ⟨i,pos,ty⟩ := paired.mp hit
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp pos
    simp only [List.getElem_zip,Prod.mk.injEq] at eq
    have pair : (field,t) ∈ fs.attach.zip ts := paired.mpr ⟨i,List.getElem?_eq_some_iff.mpr ⟨_,eq.1⟩,ty⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true room,
      fits_of_aligned (List.all_eq_true.mp h.2 _ pair) (ObjectCodec.aligned_part ok child)⟩
termination_by sizeOf obj
decreasing_by
  · subst obj; simp; omega
  · subst obj; exact ObjectCodec.smaller child

def StoreLayout (rs : List Record) (shape : ObjectShape) (ty : Ty) : Prop :=
  ObjectShape.describes rs shape ty ∧ Objects.fits rs shape (layout rs ty)

/-- A declared layout with positive alignments fits without checking
    every element of a fixed array. Zero alignments still use the offsets. -/
instance (rs shape ty) : Decidable (StoreLayout rs shape ty) :=
  decidable_of_iff (ObjectShape.describes rs shape ty ∧
    (ObjectCodec.aligned shape ∨ Objects.fits rs shape (layout rs ty)))
    ⟨fun ⟨spec,room⟩ => ⟨spec,room.elim (fits_of_aligned (represents spec)) id⟩,
      fun ⟨spec,room⟩ => ⟨spec,.inr room⟩⟩

end Objects

private theorem writeRan (read : readByteView s dst = .ok parent) (at_ : readArg s idx = .ok position)
    (load : liveAt s src = .ok value) :
    ∃ ok n, runOp policy s mem (.object (.write dst idx src shape)) = .ok ⟨ok,s,n⟩ := by
  simp only [runOp,objectOp,read,at_,load,bind,Except.bind]
  split <;> exact ⟨_,_,rfl⟩

theorem writeItem (read : readByteView s dst = .ok parent) (at_ : readArg s idx = .ok position)
    (good : ObjectShape.describes rs shape ty) (fit : Objects.fits rs shape (layout rs ty))
    (held : s[src]! = some v) (valid : (Entry.Data.item shape).accepts v) :
    ∃ ok n, runOp policy s mem (.object (.write dst idx src shape)) = .ok ⟨ok,s,n⟩ ∧
      Confined (covers (extent shape.layout.size parent)) mem n := by
  have typed := Entry.Data.stored valid (represents good)
  obtain ⟨ok,n,ran⟩ := writeRan (policy := policy) (mem := mem) (shape := shape) read at_ (liveAt_iff.mpr held)
  obtain ⟨_,same,only⟩ := Objects.written ran fit (fun _ got => Option.some.inj (held.symm.trans got) ▸ typed)
  cases Except.ok.inj (same.symm.trans read)
  have room := parent.extent_mono (Nat.le_max_right 1 shape.layout.size)
  exact ⟨ok,n,ran,only.weaken fun _ _ hit => hit.inside room⟩

end Vive.Core.Reference.Interleaving
