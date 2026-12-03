-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.FrameOccupancy.Balance
import Vive.Core.Reference.Typing.Host

/-! Host projections read scalar or borrowed fields from their nominal record or slice. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

private def hostValue (t : Ty) := t matches .word | .boolean | .host _ | .bytes

private theorem host_light {t : Ty} (value : hostValue t) :
    disposable rs (.data (layout rs t)) ∧ disposable rs (.store (layout rs t)) := by
  cases t <;> first | contradiction | exact ⟨rfl,rfl⟩ | rename_i kind; cases kind <;> exact ⟨rfl,rfl⟩

private theorem host_field (nominals : ∀ r ∈ g.records, Nominal g.records r)
    (shape : Host g (.field d i name member j)) : hostValue (g.ty d) := by
  obtain ⟨_,r,hit,view,field,pos,_,eq⟩ := shape
  have found : g.records.find? (·.name == name) = some r := by simpa [Env.record,findDecl?] using hit
  have ty := (nominals _ (List.mem_of_find?_eq_some found)).2.2.2 field (List.mem_of_getElem? pos)
  simp only [FieldType,view,↓reduceIte] at ty
  rw [← eq]
  have allowed := ty.1
  split at allowed <;> first | contradiction | rename_i eq; rw [eq]; rfl

private theorem host_get (shape : Host g (.get d i x)) : hostValue (g.ty d) := by
  simp only [Host,Ty.hostElement?] at shape
  split at shape <;> try contradiction
  all_goals rw [← Option.some.inj shape]; rfl

theorem Realizes.host_cost (st : Realizes g f s) (forms : RecordForms g.records) (nominals : ∀ r ∈ g.records, Nominal g.records r)
    (types : HasOperands g (.host op)) (reads : Reads g f (.host op)) (enough : Asset.capacity.frame s ≤ m.held)
    (ran : runOp policy s m (.host op) = .ok out) : Ownership.Step s m out := by
  have known : (FrameOccupancy.Composition.host g.records (row g f) (.host op)).isSome := by
    have refs := sources reads
    have shape := types.1
    cases op <;> operand_facts at refs
    case textEq => rfl
    case field d i name member j =>
      obtain ⟨ts,prod,idx⟩ := host_field_layout forms shape
      obtain ⟨old,new⟩ := host_light (rs := g.records) (host_field nominals shape)
      have plain := row_disposable (st.write_bound types (i := d) (by write_port)) old
      have row_ : (row g f)[i]!.kind = some (.reference (.named name [])) := by rw [refs,shape.1]; rfl
      simp [FrameOccupancy.Composition.host,row_,prod,idx,plain,new]
    case get d i x =>
      obtain ⟨old,new⟩ := host_light (rs := g.records) (host_get (x := x) shape)
      have plain := row_disposable (st.write_bound types (i := d) (by write_port)) old
      have row_ : (row g f)[i]!.kind = some (.slice (g.ty d)) := by rw [refs,host_element (x := x) shape]; rfl
      simp [FrameOccupancy.Composition.host,row_,plain,new]
  obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp known
  have seen := @Realizes.facts Resources.unrestricted _ _ _ #[] st.forget
  letI := Resources.unrestricted
  exact (FrameOccupancy.Composition.host_sound seen ran e).cost enough

end Vive.Core.Reference.Typed
