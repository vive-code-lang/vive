-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Simple
import Vive.Core.Reference.FrameOccupancy.Operations
import Vive.Core.Reference.Typing.Host
import Vive.Core.Typing.Outputs
import Vive.Core.Loans.Shared

/-! Host projections read scalar or borrowed fields from their nominal record or slice. -/

namespace Vive.Core.Reference.Typed
open Typing Ownership
open FrameOccupancy.Composition (layout Shaped chose source_slot)

variable {r : Resources}

export Typing (hostValue host_field host_get)

private theorem host_light {t : Ty} (value : hostValue t) :
    disposable rs (.data (layout rs t)) ∧ disposable rs (.store (layout rs t)) := by
  cases t <;> first | contradiction | exact ⟨rfl,rfl⟩ | rename_i kind; cases kind <;> exact ⟨rfl,rfl⟩

theorem Realizes.host_cost (st : Realizes g f s) (forms : RecordForms g.records) (nominals : ∀ r ∈ g.records, Nominal g.records r)
    (types : HasOperands g (.host op)) (reads : Reads g f (.host op)) (enough : Asset.capacity.frame s ≤ m.held)
    (ran : runOp policy s m (.host op) = .ok out) : Ownership.Step s m out := by
  have known : (FrameOccupancy.Composition.host g.records (row g f) (.host op)).isSome := by
    have refs := sources reads
    have shape := types.1
    cases op <;> operand_facts at refs
    case shareBytes d i =>
      have old : disposable g.records (.data (layout g.records (g.ty d))) := by
        rw [window_layout (WindowHomes.sharesOctets_read shape).1]; rfl
      have plain := row_disposable (st.write_bound types (i := d) (by write_port)) old
      simp only [FrameOccupancy.Composition.host,FrameOccupancy.Composition.received_some,plain]
      rfl
    case table d home rows =>
      have items : ∀ i ∈ rows, (row g f)[i]!.kind = some .bytes := by
        intro i hit
        rw [refs.1 i hit,shape.2.2 i hit]
        rfl
      have old : disposable g.records (.data (layout g.records (g.ty d))) := by rw [shape.1]; rfl
      have plain := row_disposable (st.write_bound types (i := d) (by write_port; simp)) old
      simp only [FrameOccupancy.Composition.host,if_pos items,FrameOccupancy.Composition.received_some,plain]
      rfl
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
