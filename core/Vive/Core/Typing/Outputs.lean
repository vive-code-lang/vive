-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands
import Vive.Core.Typing.Permissions
import Vive.Core.Loans.Octets

/-! The types of scalar assignments and reads of host fields. They are
    shared by the position analysis and the physical ownership proof. -/
namespace Vive.Core.Typing

private theorem integer_scalar {t : Ty} (domain : t.intDomain? = some k) : t.isScalar := by
  cases t <;> first | rfl | contradiction

theorem scalar_type (types : Typing.Scalar g (g.ty d) expr) :
    (g.ty d).isScalar ∨ (.copy,g.ty d) ∈ usedBy g (.scalar d expr) := by
  cases expr <;> simp only [Typing.Scalar] at types
  case copy | project => exact .inr List.mem_cons_self
  case toInt => exact .inl (integer_scalar types.1)
  case integer =>
    have kind := types.1
    split at kind
    · rw [kind.1]; exact .inl rfl
    · exact .inl (integer_scalar kind)
  all_goals first | rw [types.1]; exact .inl rfl | rw [types]; exact .inl rfl

def hostValue (t : Ty) := t matches .word | .boolean | .host _ | .bytes

theorem host_field_form (nominals : ∀ r ∈ g.records, Nominal g.records r)
    (shape : Host g (.field d i name member j)) : (g.ty d matches .word | .boolean | .host _) := by
  obtain ⟨_,r,hit,view,field,pos,_,eq⟩ := shape
  have found : g.records.find? (·.name == name) = some r := by simpa [Env.record,findDecl?] using hit
  have ty := (nominals _ (List.mem_of_find?_eq_some found)).2.2.2 field (List.mem_of_getElem? pos)
  simp only [FieldType,view,↓reduceIte] at ty
  rw [← eq]
  exact ty.1

theorem host_field (nominals : ∀ r ∈ g.records, Nominal g.records r)
    (shape : Host g (.field d i name member j)) : hostValue (g.ty d) := by
  have allowed := host_field_form nominals shape
  split at allowed <;> first | contradiction | rename_i eq; rw [eq]; rfl

theorem mutable_lender (h : Shape g (.returnOctets v root true)) : g.ty root = .buf .octet := by
  have mutView := h.2.mp rfl
  have src := h.1
  rw [mutView] at src
  rcases Ty.octet_view src with ⟨wrong,_⟩ | ⟨_,buffer⟩
  · contradiction
  exact buffer

theorem host_get (shape : Host g (.get d i x)) : hostValue (g.ty d) := by
  simp only [Host,Ty.hostElement?] at shape
  split at shape <;> try contradiction
  all_goals rw [← Option.some.inj shape]; rfl

end Vive.Core.Typing
