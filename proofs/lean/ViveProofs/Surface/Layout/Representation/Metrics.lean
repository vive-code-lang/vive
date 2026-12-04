-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Installed
import ViveProofs.Surface.Layout.Order.Declarations

/-! The checked type readers return the representation size, owner
    count and record presence declared by the product/variant equations. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

structure Certified (e : TypeEnv) : Prop where
  order : Ordered e e.layouts
  distinct : Distinct e
  resources : SeparateResources e

theorem Certified.equations (h : Certified e) : Satisfies e := Representation.equations h.order

theorem Certified.unique (h : Certified e) (other : Satisfies {e with layouts := alt}) (k : String) :
    e.layouts[k]? = alt[k]? := Representation.unique h.order other k

private theorem member {m : Std.HashMap String α} (hit : m[k]? = some v) : k ∈ m := by
  simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]

private theorem owners {e : TypeEnv} (hit : e.layouts[k]? = some layout) (no : k ∉ e.resources) :
    e.ownerCount (.named k) = layout.owners := by
  have free : e.resources.contains k = false := by simpa [Std.HashMap.mem_iff_contains] using no
  simp [TypeEnv.ownerCount,hit,free]

theorem Certified.width (h : Certified e) : slots e.layouts = e.width := funext fun t => (h.equations.complete.width t).symm

/-- An owning product uses one physical place. A copyable one occupies
    the sum of its field widths. Owner counts always add over fields. -/
theorem Certified.product (h : Certified e) (rec_ : e.records[k]? = some fs) :
    e.width (.named k) = (if product e.ownerCount fs = 0 then product e.width fs else 1) ∧
    e.ownerCount (.named k) = product e.ownerCount fs ∧ e.hasRecord (.named k) = true := by
  have stored := (h.equations k).trans (product_formula rec_)
  have no := h.resources k (.inl (member rec_))
  refine ⟨?_,owners stored no,?_⟩
  · rw [(Measure.known stored).width,record,h.width]
  · simp [TypeEnv.hasRecord,Std.HashMap.contains_eq_isSome_getElem?,rec_]

/-- A named variant occupies one tag plus the largest arm width, and
    has the maximum of the arms’ cumulative owner counts. -/
theorem Certified.variant (h : Certified e) (sum : e.sums[k]? = some vs) :
    e.width (.named k) = 1 + largest e.width vs ∧
    e.ownerCount (.named k) = largest e.ownerCount vs ∧
    e.hasRecord (.named k) = (vs.flatMap Prod.snd).any e.hasRecord := by
  have rec_ : e.records[k]? = none := Std.HashMap.getElem?_eq_none (fun found => distinct_iff.mp h.distinct k found (member sum))
  have stored := (h.equations k).trans (variant_formula rec_ sum)
  have no := h.resources k (.inr (member sum))
  refine ⟨?_,owners stored no,?_⟩
  · rw [(Measure.known stored).width,Representation.variant,h.width]
  · simp [TypeEnv.hasRecord,Std.HashMap.contains_eq_isSome_getElem?,rec_,stored,Representation.variant]

theorem Certified.result (h : Certified e) (x y) :
    e.width (.result x y) = 1 + max (e.width x) (e.width y) ∧
    e.ownerCount (.result x y) = max (e.ownerCount x) (e.ownerCount y) ∧
    e.hasRecord (.result x y) = (e.hasRecord x || e.hasRecord y) := by
  rw [←h.width,slots,TypeEnv.ownerCount,TypeEnv.hasRecord]
  exact ⟨rfl,rfl,rfl⟩

theorem Certified.single (h : Certified e) (key : ¬Vertex e k) :
    e.width (.named k) = 1 ∧ e.ownerCount (.named k) = (if k ∈ e.resources then 1 else 0) ∧ e.hasRecord (.named k) = false := by
  have no := h.equations.unlisted key
  have rec_ : e.records.contains k = false := by
    have left : k ∉ e.records := fun x => key (.inl x)
    simpa [Std.HashMap.mem_iff_contains] using left
  rw [←h.width]
  simp [slots,TypeEnv.ownerCount,TypeEnv.hasRecord,Std.HashMap.mem_iff_contains,no,rec_]

end ViveProofs.Surface.Layout.Representation
