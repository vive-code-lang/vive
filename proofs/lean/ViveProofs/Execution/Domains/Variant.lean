-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Product
import Vive.Core.Reference.Typing.VariantLayout

/-! A representable tag selects the exact refined payload. Opening a borrowed case wraps its fields as references. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env}

theorem State.inject (h : State g s) (forms : RecordForms g.records) (fits : Typed.WordTags g.records)
    (shape : Shape g (.inject dst tag ids)) (run : runOp policy s m (.inject dst tag ids) = .ok out) :
    Values g.records g.slots out.slots := by
  obtain ⟨_,ts,kind,idx,eq,size⟩ := Typed.payload_layout forms shape.2
  change ts = ids.map g.ty at eq
  obtain ⟨vs,read,done⟩ := Result.bind_ok run
  cases done
  apply (h.values.remove ids).put
  exact .from kind rfl (.choice (by rw [size fits,idx,eq]) (h.gather read))

private theorem State.selected (h : State g s) (kind : Typed.Variant g.records (g.ty src) tags borrowed)
    (read : variantAt s src borrowed = .ok (tag,payload)) (choice : tags[tag]? = some ts) :
    Contents g.records (.product ts) (.record payload) := by
  obtain ⟨v,live,next⟩ := Result.bind_ok read
  have valid := h.read live
  cases borrowed
  · cases valid.atType kind with
    | plain => contradiction
    | choice active fields =>
      cases next
      cases Option.some.inj (choice.symm.trans active)
      exact fields
  obtain ⟨t,ty,layout_⟩ := kind
  rw [ty] at valid
  cases valid.children with
  | plain => contradiction
  | reference item =>
    cases item.atType layout_ with
    | plain => contradiction
    | choice active fields =>
      cases next
      cases Option.some.inj (choice.symm.trans active)
      exact fields

private theorem Contents.referenced (h : Contents rs (.product ts) (.record vs)) :
    Contents rs (.product (ts.map Ty.ref)) (.record (vs.map Value.reference)) := by
  cases h with
  | plain => contradiction
  | product len fields =>
    refine .product (by simp [len]) ?_
    intro ty w hit
    rw [List.zip_map_left,List.zip_map_right,List.map_map] at hit
    obtain ⟨⟨t,v⟩,pair,eq⟩ := List.mem_map.mp hit
    cases eq
    exact (fields _ _ pair).ref

theorem State.caseOf (h : State g s) (forms : RecordForms g.records) (shape : Shape g (.caseOf src tag ids borrowed))
    (run : runOp policy s m (.caseOf src tag ids borrowed) = .ok out) : Values g.records g.slots out.slots := by
  obtain ⟨tags,ts,kind,choice,eq,_⟩ := Typed.payload_layout forms shape.2
  obtain ⟨⟨i,payload⟩,read,done⟩ := Result.bind_ok run
  dsimp only at done
  split at done
  · cases done; exact h.values
  rename_i active
  have eqTag : i = tag := by simpa using active
  cases eqTag
  have values := h.selected kind read choice
  cases borrowed <;> cases done
  · change ts = ids.map g.ty at eq
    rw [eq] at values
    exact (h.values.clear src).spread values
  have fields := values.referenced
  change ts.map Ty.ref = ids.map g.ty at eq
  rw [eq] at fields
  simpa [List.zip_map_right,List.foldl_map] using h.values.spread fields

end ViveProofs.Execution.Domains
