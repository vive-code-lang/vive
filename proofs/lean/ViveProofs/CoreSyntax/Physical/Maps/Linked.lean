-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Inventory
import ViveProofs.CoreSyntax.Physical.Maps.Publication

/-! Source declaration admission publishes every concrete instance
    under the actual layout sets in the original module inventory. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (Proc LayoutSet)
open Vive.Source (Module Declaration)
open Vive.Frontend (locatedLine declarations)
open Linked (RowKind)

def Workers (ms : List Module) (sets : List LayoutSet) (ps : List Proc) :=
  ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ∀ hidden args, d.header.words = start hidden args →
    Published sets (m.file.getD "") (locatedLine (m.file.getD "") d.header).location hidden args ps

theorem linked (h : declarations ms = .ok out) :
    ∃ sets, Inventory ms sets ∧ Workers ms sets out.program.procs := by
  obtain ⟨_,_,scope,layout,compiled⟩ := Linked.declarations_iff.mp h
  have origin := Layouts.resolve layout
  refine ⟨scope.sets,?_,?_⟩
  · unfold Inventory
    rw [← RowKind.layout.retained origin]
    exact plan compiled
  · intro m unit d mem hidden args start
    obtain ⟨after,present,same⟩ := origin.target unit
    obtain ⟨row,there,retained⟩ := same.decls.target mem
    have result := emitted compiled present there (retained.header.symm ▸ start)
    rwa [same.file,retained.header] at result

theorem Published.shape (h : Published sets file loc hidden args ps) (valid : Domains sets) : Shape args :=
  let ⟨hd,_,form,variants,_⟩ := h
  ⟨hd,form,variants.lexical valid⟩

theorem Published.count (h : Published sets file loc hidden args ps) (valid : Domains sets) :
    ∃ hd dims instances, HeaderForm args hd ∧ Params sets [] [hd.src,hd.dst] dims ∧
      Types.Each (Variant hd.name hd.src hd.dst) (grid dims) instances ∧
      instances.length = Maps.count dims ∧ 0 < Maps.count dims ∧
      ∀ x ∈ instances, made hd file loc hidden x ∈ ps := by
  obtain ⟨hd,vs,form,⟨dims,params,items⟩,included⟩ := h
  have size := sizes items
  exact ⟨_,_,_,form,params,items,size.symm.trans (grid_length dims),params.size valid,included⟩

end ViveProofs.CoreSyntax.Physical.Maps
