-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.BodyGrants
import ViveProofs.Packages.Records.Optimization
import ViveProofs.Packages.Records.Projection

namespace ViveProofs.Packages.Records
open Vive.Core Native Vive.Compiler.Package

/-- Native lowering chooses C member names, a namespace, host transport and
    interval stores after constructing the value layout. -/
def decorate (base supplied : Native.Layout) : Native.Layout :=
  {base with
    namePrefix := supplied.namePrefix
    separate := supplied.separate
    productLabels := supplied.productLabels
    viewABI := supplied.viewABI
    publicHosts := supplied.publicHosts
    runStores := supplied.runStores}

private theorem same_products (h : a.products = b.products) (t : Ty) :
    Native.Layout.isPublicObject a t = Native.Layout.isPublicObject b t := by
  cases t <;> simp only [Native.Layout.isPublicObject,h]
  case array _ e => exact same_products h e

theorem Equivalent.decorated (eq : Equivalent a b) (s : Native.Layout) :
    Equivalent (decorate a s) (decorate b s) := by
  constructor
  · exact congrArg (fun l => decorate l s) eq.fields
  · intro t h
    have left := same_products (a := decorate a s) (b := a) rfl t
    have right := same_products (a := b) (b := decorate b s) rfl t
    exact (left.trans (eq.public_types _ h)).trans right

variable {boundary : CallBoundary}

private theorem module_layout (h : Module.lower pr entry layout facts_ watch banks boundary report = .ok m) :
    m.graph = pr.graph ∧ decorate layout m.layout = m.layout ∧
      m.layout.namePrefix = layout.namePrefix ∧ m.layout.separate = layout.separate := by
  suffices ok : Result.Ensures (fun m : Module => m.graph = pr.graph ∧ decorate layout m.layout = m.layout ∧
      m.layout.namePrefix = layout.namePrefix ∧ m.layout.separate = layout.separate)
      (Module.lower pr entry layout facts_ watch banks boundary report) by
    unfold Result.Ensures at ok
    exact ok m h
  unfold Module.lower
  simp only [apply_ite (Result.Ensures _),Result.ensures_bind,Result.ensures_pure,
    decorate,and_self,implies_true,ite_self]

structure Generated (g : Checked) (l : Lowering) : Prop where
  records : l.graph.records = g.records
  inputs : slots l.graph ⊆ slots g
  layout : ∃ base, Native.Layout.make l.graph (slots l.graph) = .ok base ∧ decorate base l.layout = l.layout

theorem lowered_layout (ran : Lowering.prepare g entry naming watch fresh boundary (Native.Layout.forSlots make)
      plan_ policy opts separate imports abi report images = .ok l)
    (generated : (∃ h, make = (Native.Layout.qualified (publicHosts := h))) ∨ make = Native.Layout.make) :
    Generated g l ∧ l.layout.namePrefix = naming ∧ l.layout.separate = separate := by
  unfold Lowering.prepare at ran
  cases hit : abi.cBinding? <;> rw [hit] at ran <;> obtain ⟨_,_,h⟩ := Result.bind_ok ran
  all_goals
    obtain ⟨pr,calc_,h⟩ := Result.bind_ok h
    obtain ⟨layout,made,h⟩ := Result.bind_ok h
    obtain ⟨base,raw,unchanged⟩ : ∃ base, Native.Layout.make pr.graph (slots pr.graph) = .ok base ∧
        ∀ rest, decorate base rest = decorate layout rest := by
      rcases generated with ⟨_,rfl⟩ | rfl
      · obtain ⟨base,raw,named⟩ := Result.bind_ok made
        obtain ⟨_,_,eq⟩ := Result.bind_ok named
        cases eq
        exact ⟨base,raw,fun _ => rfl⟩
      · exact ⟨layout,made,fun _ => rfl⟩
    obtain ⟨records,subset⟩ := optimized calc_
    dsimp only at h
    generalize Vive.HostView.ABI.cBinding? _ = binding at h
    cases binding <;> obtain ⟨_,_,h⟩ := Result.bind_ok h
    all_goals
      obtain ⟨m,built,done⟩ := Result.bind_ok h
      cases done
      obtain ⟨graph,fields,prefix_,distinct⟩ := module_layout built
      have same : (opts.debugInfo.elim m m.withDebug).graph = pr.graph := by
        cases opts.debugInfo <;> exact graph
      have original : decorate base (opts.debugInfo.elim m m.withDebug).layout = (opts.debugInfo.elim m m.withDebug).layout := by
        rw [unchanged]
        cases opts.debugInfo <;> exact fields
      refine ⟨⟨(congrArg Checked.records same).trans records,by simpa only [same] using subset,
        base,by simpa only [same] using raw,original⟩,?_,?_⟩
      · cases opts.debugInfo <;> exact prefix_
      · cases opts.debugInfo <;> exact distinct

theorem prepared {r : Recipe} (ok : r.prepare naming = .ok (g,l)) :
    Generated g l ∧ g.records = r.records ∧ slots g = WorkerRecipe.types r.bodies := by
  constructor
  · obtain ⟨_,ran,eq⟩ := Result.bind_ok ok
    cases eq
    exact (lowered_layout ran (.inr rfl)).1
  rw [BodyGrants.input ok,Compiler.ByteLiterals.intern_eq]
  constructor
  · rfl
  · have same (pool) (s : Slot) : (Compiler.ByteLiterals.reindex pool s).ty = s.ty := by
      unfold Compiler.ByteLiterals.reindex
      split <;> rfl
    simp only [BodyGrants.image,slots,WorkerRecipe.types,List.flatMap_map,Compiler.ByteLiterals.relocate,
      Proc.slots,List.map_append,List.map_map,Function.comp_def,same]
    rfl

end ViveProofs.Packages.Records
