-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Records.Lowering

/-! VC-017. Relate the pruned record catalog of a recipe to the full
    selected package graph, after all optimizer rewrites and context
    clones. A header-inline recipe uses the same record inventory. -/
namespace ViveProofs.Packages.Records
open Vive.Core Native Vive.Compiler.Package

structure FromFull (p : Checked) (r : Recipe) (l : Lowering) : Prop where
  slots : Records.slots l.graph ⊆ roots r
  projected : Projection p l.graph (Records.slots l.graph)
  layout : ∃ raw, Native.Layout.make p (Records.slots l.graph) = .ok raw ∧
    Equivalent (decorate raw l.layout) l.layout

private theorem slots_subset (h : bs ⊆ whole) : WorkerRecipe.types bs ⊆ WorkerRecipe.types whole := by
  intro t m
  obtain ⟨q,read,here⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨q,h read,here⟩

theorem from_recipe {src r : Recipe} (read : recordsFor p (roots src) = .ok src.records)
    (local_ : r.records = src.records) (part : r.bodies ⊆ src.bodies ++ src.inlineBodies)
    (ok : r.prepare naming = .ok (g,l)) : FromFull p src l := by
  obtain ⟨built,records,sigs⟩ := prepared ok
  have sub : slots l.graph ⊆ roots src := by
    intro t h
    exact slots_subset part (sigs ▸ built.inputs h)
  have rows : recordsFor p (roots src) = .ok l.graph.records := by rw [built.records,records,local_,read]
  have same := projection rows (fun _ h => Native.Layout.Required.root (sub h))
  obtain ⟨added,suffix,final⟩ := built.layout
  obtain ⟨common,layout,eq⟩ := same.source suffix
  exact ⟨sub,same,common,layout,final ▸ eq.decorated l.layout⟩

theorem FromFull.types (h : FromFull p r l) :
    Native.Layout.Inventory p (Records.slots l.graph) l.layout.types ∧
      Vive.Analysis.Postorder.Ordered (declarationDependencies p) l.layout.types ∧
      (l.layout.recursiveDrops ↔ Native.Layout.Recursive p (Records.slots l.graph)) := by
  obtain ⟨base,used,same⟩ := h.layout
  have facts := Native.Layout.make_exact used
  have ty := congrArg Native.Layout.types same.fields
  change base.types = l.layout.types at ty
  have cycle := congrArg Native.Layout.recursiveDrops same.fields
  change base.recursiveDrops = l.layout.recursiveDrops at cycle
  rw [←ty,←cycle]
  exact ⟨facts.inventory,facts.earlier,facts.recursive⟩

theorem FromFull.ctype (h : FromFull p r l) (read : Native.Layout.make p (Records.slots l.graph) = .ok full)
    (used : Native.Layout.Required p.records (Records.slots l.graph) t) :
    (decorate full l.layout).ctype t = l.layout.ctype t := by
  obtain ⟨_,source,same⟩ := h.layout
  cases Except.ok.inj (source.symm.trans read)
  exact same.ctype _ ((Native.Layout.make_exact read).inventory.required.mpr used)

theorem compiled_layout {req : LinkRequest} (run : req.compile units = .ok out) :
    ∃ p place ws hs, link units = .ok p ∧
      Plans.Certificate p req.exports req.trusted (req.options units) (.ofList req.objectCalls) (.ofList req.archiveWorkers)
        req.closed req.selection out place ws hs ∧
      ∀ r ∈ out.units, ∀ name g l,
        (r.prepare name = .ok (g,l) ∨
          ({r with bodies := r.inlineBodies, effects := []} : Recipe).prepare name = .ok (g,l)) →
        FromFull place.workers.graph r l := by
  obtain ⟨p,loc,ws,hs,read,h⟩ := Plans.compiled run
  refine ⟨p,loc,ws,hs,read,h,fun r mem _ _ _ ran => ?_⟩
  have emits := inputs h mem
  cases ran with
  | inl ok => exact from_recipe emits rfl (fun _ hit => List.mem_append_left _ hit) ok
  | inr ok =>
    exact from_recipe (r := {r with bodies := r.inlineBodies,effects := []}) emits rfl (fun _ hit => List.mem_append_right _ hit) ok

end ViveProofs.Packages.Records
