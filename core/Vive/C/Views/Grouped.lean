-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Grouped.Interval

/-! Switch from the individual checks to a combined check only
    when the helper accepts the entire proposed result interval. -/
namespace Vive.C.Views
open Core.ByteRanges

def Grouped.check (g : Grouped) (a : Addresses) (h : Helpers) :=
  let view := g.view.range a
  h.valid view && !h.overlap view (g.block a)

def allowed (a : Addresses) (grouped : Option Grouped) (tests : List Test) (h := Helpers.specified) :=
  match grouped with
  | some g => if h.valid (g.block a) then g.check a h else passed a tests h
  | none => passed a tests h

def Coverage (rs : List Region) (grouped : Option Grouped) (tests : List Test) :=
  Covers rs tests ∧ ∀ g ∈ grouped, g.proper rs

instance : Decidable (Coverage rs g tests) := by unfold Coverage; infer_instance

theorem Grouped.checked (g : Grouped) (a : Addresses) (proper_ : g.proper rs) (link : Helpers.Linked h)
    (ok : h.valid (g.block a)) : g.check a h ↔ Admitted a rs := by
  rw [link.valid] at ok
  obtain ⟨_,layout_⟩ := g.layout a proper_ ((valid_iff _).mp ok)
  rw [proper_.1,layout_.admitted]
  simp only [Grouped.check,Bool.and_eq_true,Bool.not_eq_true',link.valid]
  by_cases view_ : valid (g.view.range a)
  · rw [link.overlap _ _ view_ ok,overlapOffset_eq view_ ok,no_overlap_iff,valid_iff]
  · rw [←valid_iff]
    simp [view_]

theorem Coverage.linked (proof : Coverage rs group_ tests) (link : Helpers.Linked h) (a : Addresses) :
    allowed a group_ tests h ↔ Admitted a rs := by
  cases group_ with
  | none => exact proof.1.linked link a
  | some g =>
    simp only [allowed]
    split
    · exact g.checked a (proof.2 _ rfl) link (by assumption)
    · exact proof.1.linked link a

theorem Coverage.exact (proof : Coverage rs group_ tests) (a : Addresses) :
    allowed a group_ tests ↔ Admitted a rs :=
  proof.linked ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩ a

/-- Changing slot numbers does not affect validity or exclusivity when
    the actual intervals, permissions and distinct positions agree. -/
theorem Admitted.reindex (f : Region → Region)
    (same : ∀ v ∈ rs, (f v).range b = v.range a)
    (mode : ∀ v ∈ rs, (f v).writable = v.writable)
    (inject : ∀ v ∈ rs, ∀ w ∈ rs, f v = f w ↔ v = w) :
    Admitted a rs ↔ Admitted b (rs.map f) := by
  have policy (addr) (xs) : Admitted addr xs ↔
      (∀ v ∈ xs, (v.range addr).fits) ∧ (∀ v ∈ xs, ∀ w ∈ xs, v ≠ w → v.writable → Region.apart addr v w) :=
    ⟨fun h => ⟨h.fits,h.separate⟩,fun h => ⟨h.1,h.2⟩⟩
  simp (config := {contextual := true}) only [policy,List.forall_mem_map,ne_eq,inject,mode,Region.apart,same]

end Vive.C.Views
