-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Object.Selection

/-! Every label of an object route names a field in a
    product declaration, including nested projections. -/
namespace ViveProofs.CoreSyntax.StorageOp.Object
open Vive.Core
open Vive.Core.Reference
open ObjectShape (describes)

private theorem plain (h : describes rs (.product a fs) (.named n args)) (hit : rs.find? (·.name == n) = some r) :
    r.cases = [] := by
  rw [describes,hit] at h
  simp only [Option.any_some,Bool.and_eq_true,List.isEmpty_iff] at h
  exact h.1.1.1.2

private theorem names (fields : FieldsNamed rs) (ok : describes rs obj root)
    (route : ObjectCodec.Names rs root labels ids leaf) : ∀ key ∈ labels, Header.Name key := by
  induction route generalizing obj with
  | root => simp
  | field found index _ ih =>
    obtain ⟨a,fs,rfl⟩ := full ok
    obtain ⟨member,eq⟩ := ObjectCodec.by_name index
    obtain ⟨next,_⟩ := ObjectCodec.field found (ObjectCodec.generated ok) member
    refine List.forall_mem_cons.mpr ⟨?_,ih (ObjectShape.ofType_describes next)⟩
    rw [←eq]
    exact fields.selected _ (List.mem_of_find?_eq_some found) (plain ok found) (List.mem_zipIdx_iff_getElem?.mpr member)

theorem Selection.names (fields : FieldsNamed rs) (h : Selection rs root target labels p) :
    ∀ key ∈ labels, Header.Name key := by
  obtain ⟨_,_,ok,_,_,_,_,route,_⟩ := h
  exact Object.names fields ok route

end ViveProofs.CoreSyntax.StorageOp.Object
