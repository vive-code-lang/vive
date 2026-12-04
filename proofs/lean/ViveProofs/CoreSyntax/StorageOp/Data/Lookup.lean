-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Selection

/-! Nominal selection and the first ordinal matching a source
    spelling. Products are opened subject to representation
    visibility in the calling module. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core

theorem lookup : Check.findRecord p n = .ok r ↔ First p.records Record.name n r := by
  rw [←record_iff,Check.findRecord]
  cases findDecl? _ _ _ <;> simp

theorem index_iff (xs : List α) (key : α → String) :
    xs.findIdx? (fun x => key x == name) = some i ↔ Index (xs.map key) name i := by
  simp [Index,List.findIdx?_eq_some_iff_getElem]

theorem label {xs : List α} {key : α → String} (named : ∀ x ∈ xs, Header.Name (key x))
    (i : Index (xs.map key) name j) : Header.Name name := by
  obtain ⟨inside,e,_⟩ := i
  obtain ⟨f,m,eq⟩ := List.mem_map.mp (List.getElem_mem (l := xs.map key) inside)
  rw [←e,←eq]
  exact named f m

def Open (origin : String) (r : Record) := r.isHostOwned = false ∧ r.vtable = [] ∧
  ((r.isPrivate = false ∧ r.isResource = false) ∨ origin = r.origin)

theorem open_iff : (r : Record).canOpenFrom (some origin) ↔ Open origin r := by
  simp [Record.canOpenFrom,Open,and_assoc]

end ViveProofs.CoreSyntax.StorageOp.Data
