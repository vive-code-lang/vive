-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Path
import Vive.Core.Reference.ObjectCodec.Disjoint

/-! Independent success condition and memory effect of one indexed
    assignment. Selecting a member requires a representable enclosing
    row. Both kinds of store require external storage and an in-bounds index. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference ObjectCodec
open Interleaving (valid)
open Interleaving.Objects (scale)

variable {rs : List Record} {ty child leaf : Ty} {shape s target : ObjectShape}
  {pr : ObjectShape.Projection} {route : ObjectCodec.Route} {v : ByteView} {i : Nat}
  {part : Part Nat} {parts : List (Part Nat)} {r : Resolved part rs ty child pr s route}
  {old item : Value} {m after : Memory}

def Admitted (rs : List Record) (ty : Ty) (shape : ObjectShape) (m : Memory) (v : ByteView) (i : Nat)
    (parts : List (Part Nat)) (leaf : Ty) :=
  (i < v.length ∧ v.external) ∧ (∃ ids, Member rs ty parts leaf ids) ∧ (parts ≠ [] → ∃ row, ValueAt shape m v i row)

theorem Admitted.whole : Admitted rs ty shape m v i [] ty ↔ i < v.length ∧ v.external :=
  ⟨And.left,fun h => ⟨h,⟨[],.done⟩,by simp⟩⟩

theorem Admitted.through (r : Resolved part rs ty child pr s route) (focus : Focus r.resolution m v i old) :
    Admitted rs ty pr.parent m v i (part::parts) leaf ↔
      Admitted rs child s m (projection pr v i) part.place parts leaf := by
  constructor
  · rintro ⟨⟨_,ext⟩,⟨_,sel⟩,_⟩
    obtain ⟨fit,tail_⟩ := r.remaining sel
    obtain ⟨_,_,row⟩ := focus.element fit
    exact ⟨⟨fit,ext⟩,tail_,fun _ => ⟨_,row⟩⟩
  · rintro ⟨⟨fit,ext⟩,⟨_,next⟩,_⟩
    exact ⟨⟨focus.value.1,ext⟩,⟨_,r.member fit next⟩,fun _ => ⟨_,focus.value⟩⟩

def patch (s : ObjectShape) (m : Memory) (v : ByteView) (at_ : Nat) (item : Value) : Memory :=
  {m with regions := v.region.set m.regions (writeObject s m.regions[v.region]! at_ item)}

theorem patch.region (has : ByteRegion.valid m.regions v.region) (external : v.external) :
    (patch s m v pos item).regions[v.region]! = writeObject s m.regions[v.region]! pos item :=
  ByteRegion.set_self has external _

def Change (rs : List Record) (ty : Ty) (shape : ObjectShape) (m : Memory) (v : ByteView) (i : Nat)
    (parts : List (Part Nat)) (leaf : Ty) (target : ObjectShape) (item : Value) (after : Memory) :=
  ∃ ids shift, Member rs ty parts leaf ids ∧ ObjectCodec.Path shape ids target shift ∧
    after = patch target m v (address shape v i + shift) item

theorem Change.whole : Change rs ty s m v i [] ty s item (rewritten s m v i item) :=
  ⟨[],0,.done,.root,rfl⟩

theorem Change.through (r : Resolved part rs ty child pr s route) (fit : part.place < pr.count)
    (sub : Change rs child s m (projection pr v i) part.place parts leaf target item after) :
    Change rs ty pr.parent m v i (part::parts) leaf target item after := by
  obtain ⟨_,_,names,path,rfl⟩ := sub
  refine ⟨_,_,r.member fit names,(r.resolution.element fit).then path,?_⟩
  rw [r.resolution.address,Nat.add_assoc]
  rfl

inductive Outcome (rs : List Record) (ty : Ty) (shape : ObjectShape) (m : Memory) (v : ByteView) (i : Nat)
    (parts : List (Part Nat)) (leaf : Ty) (target : ObjectShape) (item : Value) : Bool → Memory → Prop
  | refused (reason : ¬Admitted rs ty shape m v i parts leaf) : Outcome rs ty shape m v i parts leaf target item false m
  | wrote {after : Memory} (accept : Admitted rs ty shape m v i parts leaf)
      (exact_ : Change rs ty shape m v i parts leaf target item after) : Outcome rs ty shape m v i parts leaf target item true after

theorem Outcome.accepted (run : Outcome rs ty shape m v i parts leaf target item ok after) :
    ok = true ↔ Admitted rs ty shape m v i parts leaf := by cases run <;> simp_all

theorem Outcome.refusal (run : Outcome rs ty shape m v i parts leaf target item false after) :
    ¬Admitted rs ty shape m v i parts leaf ∧ after = m := by cases run; exact ⟨by assumption,rfl⟩

theorem Outcome.through (r : Resolved part rs ty child pr s route) (focus : Focus r.resolution m v i old)
    (sub : Outcome rs child s m (projection pr v i) part.place parts leaf target item ok after) :
    Outcome rs ty pr.parent m v i (part::parts) leaf target item ok after := by
  have same := Admitted.through (parts:=parts) (leaf:=leaf) r focus
  cases sub with
  | refused denied => exact .refused fun h => denied (same.mp h)
  | wrote fits changed => exact .wrote (same.mpr fits) (Change.through r fits.1.1 changed)

/-- Byte-level sibling preservation also holds for a raw payload
    that requires normalization when subsequently loaded. -/
theorem Outcome.preserves (run : Outcome rs ty shape m v i parts leaf target item true after)
    (at_ : Member rs ty parts leaf ids) (other : ObjectCodec.Path shape js peer off)
    (layout : aligned shape) (view : valid m (scale v shape.layout.size))
    (raw : Writable target item) (apart : siblings ids js) :
    readObject peer after.regions[v.region]! (address shape v i + off) =
      readObject peer m.regions[v.region]! (address shape v i + off) := by
  cases run with
  | wrote admissible effect =>
    obtain ⟨_,shift,ids_,path,rfl⟩ := effect
    cases (at_.unique ids_).2
    have bounds := room view admissible.1.1
    obtain ⟨left,a⟩ := path.form layout
    obtain ⟨right,b⟩ := other.form layout
    rw [patch.region (v:=v) view.1 admissible.1.2]
    exact (path.apart other layout apart _).read left right (by omega) (by omega) raw

/-- A successful member store is a logical replacement in the row as it
    stood after all operands were evaluated. Reading any sibling of the
    selected member gives its value in that row. -/
theorem Outcome.replaced (run : Outcome rs ty shape m v i parts leaf target item true after)
    (layout : aligned shape) (view : valid m (scale v shape.layout.size)) (nested : parts ≠ [])
    (repr : Representable target item) :
    ∃ ids row next, Member rs ty parts leaf ids ∧ ValueAt shape m v i row ∧
      replace row ids item = some next ∧ after = rewritten shape m v i next ∧
      readObject shape after.regions[v.region]! (address shape v i) = some next ∧ readFields next ids = .ok item ∧
      ∀ other, siblings ids other → readFields next other = readFields row other := by
  cases run with
  | wrote admissible effect =>
    obtain ⟨row,old⟩ := admissible.2.2 nested
    obtain ⟨_,_,ids,path,rfl⟩ := effect
    obtain ⟨_,edit,eq,got⟩ := path.replaced layout (room view admissible.1.1) old.2 repr
    refine ⟨_,_,_,ids,old,edit,?_,?_,replace_get edit,fun _ h => replace_other edit h⟩
    · unfold patch rewritten
      rw [eq]
    · rw [patch.region (v:=v) view.1 admissible.1.2]
      exact got

end Vive.Compiler.Correspondence.Framed.Indexed.Views
