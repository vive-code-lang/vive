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
  resolved : ∀ n, HostRecipe.Needed l e n → (HostRecipe.included l e n).decl.name = n
  closed : l.closed = r.closed
  localRoots : ∀ n ∈ u.bodies, l.localRoots.contains n = r.localRoots.contains n
  compatible : ∀ n ∈ u.bodies, l.convention.flags.getD n 0 &&& 12 = r.convention.flags.getD n 0 &&& 12

private theorem types {a b : Checked} (rec : a.records = b.records) : headerType a yes = headerType b yes := by
  funext t
  unfold headerType plainValue
  simp only [rec]

private theorem linked (pre : Header l r e u) (hit : n ∈ u.bodies)
    (same : Inputs l r u) (binding : root l e = root r e) :
    l.headerLink (root l e) n = r.headerLink (root r e) n := by
  have decl : l.workers.byName[n]!.decl = r.workers.byName[n]!.decl := declaration (same.bodies n hit)
  simp only [Placement.headerLink,binding,pre.localRoots n hit,same.shared n (.inl hit),decl]

private theorem checked (context : Context l r) (pre : Header l r e u) (hit : n ∈ u.bodies)
    (same : Inputs l r u) (binding : root l e = root r e)
    (body : HostRecipe.included l e n = HostRecipe.included r e n) :
    HostRecipe.Eligible l e n ↔ HostRecipe.Eligible r e n := by
  have decl : (HostRecipe.procedure l n).decl = (HostRecipe.procedure r n).decl := declaration (same.bodies n hit)
  have code : (HostRecipe.procedure l n).code = (HostRecipe.procedure r n).code := congrArg Body.code (same.bodies n hit)
  unfold HostRecipe.Eligible HostRecipe.Provider HostRecipe.Values
  rw [linked pre hit same binding,body]
  simp only [binding,types context.records,pre.closed,saves,decl,code,pre.compatible n hit]

theorem header_read (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (ask : e.headerInline) (pre : Header l r e u) (seen : HostRecipe.Needed l e n) : n ∈ u.bodies := by
  have atSite := ((old.inlined ask).2 _).mpr ⟨n,seen,rfl⟩
  rw [info.reads,if_pos ask]
  exact List.mem_map.mpr ⟨_,atSite,pre.resolved _ seen⟩

/-- A linked worker contributes its ABI contact as well as a body read. -/
theorem header_contact (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (ask : e.headerInline) (pre : Header l r e u) (seen : HostRecipe.Needed l e n)
    (link : l.headerLink (root l e) n) : n ∈ u.boundaries := by
  obtain ⟨eligible,member⟩ := old.inlined ask
  have provider := (eligible n seen).1
  rw [HostRecipe.Provider,if_pos link] at provider
  obtain ⟨w,leaf,_⟩ := provider
  rw [info.boundaries,List.mem_append]
  exact .inr (HostRecipe.headerLinks_iff.mpr ⟨_,(member _).mpr ⟨n,seen,rfl⟩,pre.resolved n seen,w,leaf⟩)

theorem header (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (context : Context l r) (same : Inputs l r u) (binding : root l e = root r e)
    (pre : e.headerInline → Header l r e u) : r.inlineBodies e = .ok v.inlineBodies := by
  apply HostRecipe.header_iff.mpr
  by_cases ask : e.headerInline
  · have proper := pre ask
    have known : ∀ n, HostRecipe.Needed l e n → n ∈ u.bodies := fun _ => header_read info old ask proper
    have bodies (n) (hit : HostRecipe.Needed l e n) : HostRecipe.included l e n = HostRecipe.included r e n := by
      unfold HostRecipe.included Placement.headerSource
      rw [←linked proper (known n hit) same binding]
      split
      · rename_i selected
        exact (Prod.mk.inj (same.contacts n (header_contact info old ask proper hit selected))).1
      · exact same.bodies n (known n hit)
    simp only [HostRecipe.Header,ask,↓reduceIte] at old ⊢
    obtain ⟨order,walk,allows,eq⟩ := old
    have needed := (reachableFromRoots_exact (result_of_scan walk)).2.1
    have reads := fun n mem => known n ((needed n).mp mem)
    have incl := fun n mem => bodies n ((needed n).mp mem)
    refine ⟨order,?_,fun n m => (checked context proper (reads n m) same binding (incl n m)).mp (allows n m),?_⟩
    · rw [←binding]
      apply walk.transport
      intro n used xs got
      have dep : r.dependencies (HostRecipe.procedure r n) = l.dependencies (HostRecipe.procedure l n) :=
        (same.callees context (same.bodies n (reads n used)) (keys_body (reads n used))).symm
      unfold HostRecipe.procedure at dep
      simpa only [HostRecipe.callsTo,Placement.headerTargets,dep,linked proper (reads n used) same binding] using got
    · rw [eq]
      exact List.map_congr_left incl
  · simpa [HostRecipe.Header,ask] using old

theorem leaves (info : HostRecipe.Wrapper l e v u) (old : HostRecipe.Header l e v.inlineBodies)
    (pre : e.headerInline → Header l r e u) :
    if l.boundaries.contains (root l e) then root l e ∈ u.boundaries else root l e ∈ u.bodies := by
  by_cases cut : l.boundaries.contains (root l e)
  · rw [if_pos cut,info.boundaries,if_pos cut]
    exact List.mem_append_left _ List.mem_cons_self
  · rw [if_neg cut]
    by_cases ask : e.headerInline
    · exact header_read info old ask (pre ask) (.root List.mem_cons_self)
    · rw [info.reads,if_neg ask,if_neg cut]
      exact List.mem_cons_self

end ViveProofs.Packages.Receipts
