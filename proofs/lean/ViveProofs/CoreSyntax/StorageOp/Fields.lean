-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.FieldLayout
import ViveProofs.CoreSyntax.StorageOp.Selection

/-! The physical field reader emits a visibility-checked
    declaration path. Its ordinals are stored in reverse
    order with a flag for a borrowed root. -/
namespace ViveProofs.CoreSyntax.StorageOp.Fields
open Vive.Core
open Vive.Compiler.Correspondence.Framed
open FieldLoan (Declared owner)

theorem member_iff : FieldProjection.field rs origin ty key = .ok (i,next) ↔ Declared rs origin ty key i next :=
  ⟨Declared.of_lookup, Declared.lookup⟩

def Route (rs : List Record) (origin : LayoutSite) (ty : Ty) (keys : List String) (path : PlacePath) (target : Ty) :=
  path.indirect = (owner ty).1 ∧ FieldLoan.Layout rs origin (owner ty).2 keys path.fieldsRev.reverse target

theorem route_iff : FieldProjection.resolve rs origin ty labels = .ok (path,t) ↔ Route rs origin ty labels path t :=
  ⟨FieldLoan.Layout.of_resolve,fun ⟨head,layout⟩ => layout.resolve head⟩

theorem declared_name (fields : FieldsNamed rs) (d : Declared rs origin ty key i t) : Header.Name key := by
  obtain ⟨n,args,r,f,_,hit,plain,_,_,_,get,eq,_⟩ := d
  rw [←eq]
  exact fields.selected r ((record_iff _).mp hit).member (List.isEmpty_iff.mp plain)
    (List.mem_zipIdx_iff_getElem?.mpr get)

theorem Route.names (fields : FieldsNamed rs) (h : Route rs origin ty keys path t) : ∀ k ∈ keys, Header.Name k := by
  have all {root ids target labels} (a : FieldLoan.Layout rs origin root labels ids target) :
      ∀ k ∈ labels, Header.Name k := by
    induction a with
    | root => simp
    | field item _ ih => exact List.forall_mem_cons.mpr ⟨declared_name fields item,ih⟩
  exact all h.2

end ViveProofs.CoreSyntax.StorageOp.Fields
