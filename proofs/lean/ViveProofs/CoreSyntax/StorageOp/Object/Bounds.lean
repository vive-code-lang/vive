-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Object.Generate
import ViveProofs.CoreSyntax.StorageOp.Object.Alignment
import ViveProofs.Objects.Inspection

/-! In a source-derived record environment, the named path
    fits inside the parent by construction. Its child extent
    equals the requested count times the element stride. -/
namespace ViveProofs.CoreSyntax.StorageOp.Object
open Vive.Core
open Vive.Core.Reference
open ObjectShape (describes selectWindow)

theorem Count.width (sel : Count target leaf child n) (obj : describes rs child leaf)
    (item : describes rs elem (target.getD .octet)) : n * elem.layout.size = child.layout.size := by
  cases target with
  | none =>
    have octet : describes rs (.scalar .octet) .octet := by rw [describes]; rfl
    have eq := ObjectCodec.same_shape item octet
    have size : (ObjectShape.scalar .octet).layout.size = 1 := by rw [ObjectShape.layout.eq_def]; rfl
    rw [eq,size,Nat.mul_one]; exact sel.2
  | some t =>
    rcases sel with ⟨rfl,rfl⟩|rfl
    · rw [ObjectCodec.same_shape item obj,Nat.one_mul]
    · have full : describes rs (.array n elem) (.array n t) := by simpa [describes] using item
      rw [ObjectCodec.same_shape obj full,ObjectShape.layout]

theorem Geometry.within (table : Positive rs) (h : Geometry rs t target labels out) : Within out := by
  obtain ⟨ready,_,_,_,_,names,path,elem,layout,count⟩ := h
  have child := (through names ready path).1
  have bound := (path.form (alignment table ready)).2
  unfold Within
  rw [←layout,count.width child elem]
  exact bound

theorem positive_iff (table : Positive rs) :
    selectWindow rs t goal labels = .ok p ↔ p.path = labels ∧ Geometry rs t goal labels p := by
  rw [select_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨same,g⟩ => ⟨same,g.within table,g⟩⟩

theorem frontend_iff (h : Vive.Frontend.declarations ms = .ok out) :
    selectWindow out.program.records t goal labels = .ok p ↔
      p.path = labels ∧ Geometry out.program.records t goal labels p :=
  positive_iff (positive h)

theorem admitted_law (linked : Vive.Frontend.declarations ms = .ok out)
    (read : ObjectShape.ofType out.program.records t = .ok shape) : Objects.Law shape :=
  Objects.lawful (alignment (positive linked) (ObjectShape.ofType_describes read))

end ViveProofs.CoreSyntax.StorageOp.Object
