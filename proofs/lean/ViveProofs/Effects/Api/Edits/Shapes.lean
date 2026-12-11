-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Interface
import ViveProofs.Surface.Layout.Cached

/-! The type information read by a semantic API. Equal value
    declarations, layouts and owner classification give equal
    recursive widths, field positions and reachable type sets. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

structure Shapes (a b : TypeEnv) : Prop where
  domains : a.domains = b.domains
  records : a.records = b.records
  variants : a.sums = b.sums
  layouts : a.layouts = b.layouts
  resources : a.resources = b.resources
  owners : Driver.hasOwner a = Driver.hasOwner b

theorem Shapes.width (h : Shapes a b) : a.width = b.width := by
  unfold TypeEnv.width
  rw [h.records,h.layouts,h.variants]

theorem Shapes.measures (h : Shapes a b) :
    ViveProofs.Surface.Layout.Measure a ty n ↔ ViveProofs.Surface.Layout.Measure b ty n := by
  rw [←ViveProofs.Surface.Layout.measure_iff,←ViveProofs.Surface.Layout.measure_iff]
  unfold ViveProofs.Surface.Layout.read?
  rw [h.records,h.layouts,h.variants]

theorem Shapes.fields (h : Shapes a b) : a.fields = b.fields := by unfold TypeEnv.fields; rw [h.records]

theorem Shapes.cases_ (h : Shapes a b) : a.alternatives = b.alternatives := by unfold TypeEnv.alternatives; rw [h.variants]

theorem Shapes.contains (h : Shapes a b) : a.hasRecord = b.hasRecord := by
  funext ty
  induction ty <;> simp [TypeEnv.hasRecord,h.records,h.layouts, *]

theorem Shapes.positions (h : Shapes a b) : Layout.recordFields a = Layout.recordFields b := by
  let basic (x : TypeEnv) : TypeEnv := { records := x.records, layouts := x.layouts, sums := x.sums }
  have eq : basic a = basic b := by unfold basic; rw [h.records,h.layouts,h.variants]
  change Layout.recordFields (basic a) = Layout.recordFields (basic b)
  rw [eq]

theorem Shapes.select (h : Shapes a b) : Driver.selectedTypes a = Driver.selectedTypes b := by
  unfold Driver.selectedTypes
  have r : a.isRecord = b.isRecord := by unfold TypeEnv.isRecord; rw [h.records]
  have s : a.isOutcome = b.isOutcome := by unfold TypeEnv.isOutcome; rw [h.variants]
  rw [r,s,h.fields,h.cases_]

theorem Shapes.resolve (h : Shapes a b) : a.resolve = b.resolve := by
  unfold TypeEnv.resolve TypeEnv.asType TypeEnv.declared
  rw [h.domains,h.records,h.variants,h.resources]

theorem Shapes.domain (h : Shapes a b) : a.domain = b.domain := by
  unfold TypeEnv.domain TypeEnv.declared
  rw [h.domains,h.records,h.variants,h.resources]

theorem Shapes.schemes (h : Shapes a b) : Driver.schemeRoots a = Driver.schemeRoots b := by
  unfold Driver.schemeRoots
  rw [h.resolve]

end ViveProofs.Effects.Api.Edits
