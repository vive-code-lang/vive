-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Resolve
import Vive.Core.Typing.Projection
import ViveProofs.CoreSyntax.StorageOp.Selection

/-! The field names and their ordinals trace the same path in
    the source type and its concrete object layout. The result
    selects one whole object, a fixed array, or its plain bytes. -/
namespace ViveProofs.CoreSyntax.StorageOp.Object
open Vive.Core
open Vive.Core.Reference
open ObjectShape (describes Projection)

def Count (target : Option Ty) (leaf : Ty) (child : ObjectShape) (n : Nat) :=
  match target with
  | none => child.bytePlain ∧ n = child.layout.size
  | some t => (leaf = t ∧ n = 1) ∨ leaf = Ty.array n t

def Within (p : Projection) := p.offset + p.count * p.layout.size ≤ p.parent.layout.size

def Geometry (rs : List Record) (root : Ty) (target : Option Ty) (labels : List String) (p : Projection) :=
  describes rs p.parent root ∧
    ∃ ids leaf child elem, ObjectCodec.Names rs root labels ids leaf ∧
      ObjectCodec.Path p.parent ids child p.offset ∧ describes rs elem (target.getD .octet) ∧
      elem.layout = p.layout ∧ Count target leaf child p.count

def Selection (rs : List Record) (root : Ty) (target : Option Ty) (labels : List String) (p : Projection) :=
  p.path = labels ∧ Within p ∧ Geometry rs root target labels p

theorem full (ok : describes rs shape (.named key args)) : ∃ a fields, shape = .product a fields := by
  cases shape <;> simp [describes] at ok ⊢
  have bad : false = true := ok.2
  cases bad

end ViveProofs.CoreSyntax.StorageOp.Object
