-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.State
import Vive.Core.Reference.Typing.Host
import Vive.Core.Reference.Typing.Collections

/-! Host accessors select the declared member of the supplied product or slice. Restoring an octet loan writes bytes. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env}

theorem State.host (h : State g s) (forms : RecordForms g.records) (shape : Host g op)
    (run : runOp policy s m (.host op) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨⟨_,_⟩,read,done⟩ := Result.bind_ok run
  cases op
  case table d home rows =>
    obtain ⟨_,cells,rfl⟩ := HostTable.issued run
    apply h.values.put
    rw [shape.1]
    refine .mk True.intro (.slice ?_ (by simp))
    intro v member
    obtain ⟨i,hit,held⟩ := Result.mapM_produced cells (by simpa using member)
    exact (shape.2.2 i hit) ▸ h.read held
  case textEq => cases done; exact h.values
  case field d i name member j =>
    obtain ⟨ts,prod,idx⟩ := Typed.host_field_layout forms shape
    obtain ⟨_,held,access⟩ := Result.bind_ok read
    have valid := (h.read held).children
    rw [shape.1] at valid
    cases valid with
    | plain => contradiction
    | reference target =>
      have record_ := target.atType prod
      cases record_ with
      | plain => contradiction
      | product size fields =>
        dsimp only at access
        split at access <;> try contradiction
        rename_i place
        cases access; cases done
        exact h.values.put ((Contents.product size fields).field idx place)
  case get d i x =>
    obtain ⟨_,held,access⟩ := Result.bind_ok read
    have valid := (h.read held).atType (Typed.host_element shape)
    cases valid with
    | plain => contradiction
    | @slice cells _ hi lo items bound =>
      obtain ⟨n,_,step⟩ := Result.bind_ok access
      dsimp only at step
      split at step <;> cases step <;> cases done
      · exact h.values
      apply h.values.put
      rw [getElem!_pos cells (lo+n.toNat) (by omega)]
      exact items _ (Array.getElem_mem _)

theorem State.octets (h : State g s) (shape : Shape g (.returnOctets dst src edit))
    (run : runOp policy s m (.returnOctets dst src edit) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨⟨v,after⟩,read,done⟩ := Result.bind_ok run
  cases done
  apply h.values.put
  obtain ⟨view,_,more⟩ := Result.bind_ok read
  obtain ⟨value,held,more⟩ := Result.bind_ok more
  cases edit
  · simp only [Bool.not_false,↓reduceIte,pure_bind] at more
    split at more
    · obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more
      cases done; exact h.read held
    cases more; exact h.read held
  rw [Typed.mutable_lender shape]
  cases value <;> try contradiction
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind] at more
  split at more
  · obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more
    cases done
    exact .mk True.intro (.buffer (fun _ _ => Valid.plain rfl))
  cases more
  exact .mk True.intro (.buffer (fun _ _ => Valid.plain rfl))

end ViveProofs.Execution.Domains
