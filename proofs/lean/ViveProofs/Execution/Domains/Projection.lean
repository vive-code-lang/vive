-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Values

/-! Projection of a typed path through the corresponding nested value. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env}

private theorem fields (h : Valid g.records base v) (shape : is.foldlM g.projectField base = some ty)
    (read : readFields v is = .ok out) : Valid g.records ty out := by
  induction is generalizing base v with
  | nil => cases shape; cases read; exact h
  | cons i rest ih =>
    obtain ⟨t,chosen,next⟩ := Option.bind_eq_some.mp shape
    obtain ⟨ts,layout_,member⟩ := Typed.field_layout chosen
    rw [readFields,List.foldlM_cons] at read
    obtain ⟨value,field,done⟩ := Result.bind_ok read
    cases v <;> try contradiction
    rename_i vs
    cases sel : vs[i]? <;> simp [sel] at field
    cases field
    exact ih ((h.atType layout_).field member sel) next done

theorem Values.place (h : Values g.records g.slots s) (shape : g.project i path = some ty)
    (ran : readPlace s i path = .ok v) : Valid g.records ty v := by
  obtain ⟨slot,hit,shape⟩ := Option.bind_eq_some.mp shape
  obtain ⟨_,allowed,shape⟩ := Option.bind_eq_some.mp shape
  obtain ⟨root,source,read⟩ := Result.bind_ok ran
  obtain ⟨value,live,eq⟩ := Result.bind_ok source
  have item := h i slot hit _ (slot_value live)
  cases indirect : path.indirect <;> simp only [indirect,Bool.false_eq_true,↓reduceIte] at shape eq
  · cases eq
    exact fields item shape read
  simp [indirect,guard] at allowed
  cases ty_ : slot.ty <;> simp [ty_] at allowed
  cases value <;> try contradiction
  cases eq
  rw [ty_] at item shape
  exact fields item.referenced shape read

end ViveProofs.Execution.Domains
