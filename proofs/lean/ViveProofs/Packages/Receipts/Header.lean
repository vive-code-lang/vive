-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.HostRecipe
import ViveProofs.Packages.Receipts.Worker

/-! Header payload replay with each physical body recorded by the
    wrapper receipt. Recursive calls retain their original order. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package Vive.Analysis.Reachable
open HostRecipe (root)

variable {l r : Placement} {u : UnitReads} {e : Export} {v : Recipe} {n : String}

structure Header (l r : Placement) (e : Export) (u : UnitReads) : Prop where
  resolved : ∀ n, HostRecipe.Needed l e n → (source l n).decl.name = n
  closed : l.closed = r.closed
  compatible : ∀ n ∈ u.bodies, l.convention.flags.getD n 0 &&& 12 = r.convention.flags.getD n 0 &&& 12

private theorem types {a b : Checked} (rec : a.records = b.records) : headerType a yes = headerType b yes := by
  funext t
  unfold headerType plainValue
  simp only [rec]

private theorem checked (context : Context l r) (pre : Header l r e u) (hit : n ∈ u.bodies)
    (same : Inputs l r u) (binding : root l e = root r e) :
    HostRecipe.Eligible l e n ↔ HostRecipe.Eligible r e n := by
  have decl : (HostRecipe.procedure l n).decl = (HostRecipe.procedure r n).decl := declaration (same.bodies n hit)
  have code : (HostRecipe.procedure l n).code = (HostRecipe.procedure r n).code := congrArg Body.code (same.bodies n hit)
  simp only [HostRecipe.Eligible,HostRecipe.Values,binding,types context.records,pre.closed,saves,decl,code,pre.compatible n hit]

theorem header_read (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (ask : e.headerInline) (pre : Header l r e u) (seen : HostRecipe.Needed l e n) : n ∈ u.bodies := by
  have atSite := ((old.inlined ask).2 _).mpr ⟨n,seen,rfl⟩
  rw [info.reads,if_pos ask]
  exact List.mem_map.mpr ⟨_,atSite,pre.resolved _ seen⟩

theorem header (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (context : Context l r) (same : Inputs l r u) (binding : root l e = root r e)
    (pre : e.headerInline → Header l r e u) : r.inlineBodies e = .ok v.inlineBodies := by
  apply HostRecipe.header_iff.mpr
  by_cases ask : e.headerInline
  · have proper := pre ask
    have known : ∀ n, HostRecipe.Needed l e n → n ∈ u.bodies := fun _ => header_read info old ask proper
    simp only [HostRecipe.Header,ask,↓reduceIte] at old ⊢
    obtain ⟨order,walk,allows,eq⟩ := old
    have needed := (reachableFromRoots_exact (result_of_scan walk)).2.1
    have reads := fun n mem => known n ((needed n).mp mem)
    refine ⟨order,?_,fun n mem => (checked context proper (reads n mem) same binding).mp (allows n mem),?_⟩
    · rw [←binding]
      apply walk.transport
      intro n used xs got
      have dep : r.dependencies (HostRecipe.procedure r n) = l.dependencies (HostRecipe.procedure l n) :=
        (same.callees context (same.bodies n (reads n used)) (keys_body (reads n used))).symm
      rw [HostRecipe.callsTo,dep]
      exact got
    · rw [eq]
      exact List.map_congr_left fun n m => same.bodies n (reads n m)
  · simpa [HostRecipe.Header,ask] using old

theorem leaves (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (pre : e.headerInline → Header l r e u) :
    if l.boundaries.contains (root l e) then root l e ∈ u.boundaries else root l e ∈ u.bodies := by
  by_cases cut : l.boundaries.contains (root l e)
  · rw [if_pos cut,info.boundaries,if_pos cut]
    exact List.mem_cons_self
  · rw [if_neg cut]
    by_cases ask : e.headerInline
    · exact header_read info old ask (pre ask) (.root List.mem_cons_self)
    · rw [info.reads,if_neg ask,if_neg cut]
      exact List.mem_cons_self

end ViveProofs.Packages.Receipts
