-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Contract

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

inductive Module where
  | slices
  | matching
  | comparing
  | search
  deriving DecidableEq

def Module.file : Module → String
  | .slices => "slice.vive"
  | .matching => "slice_match.vive"
  | .comparing => "slice_compare.vive"
  | .search => "slice_search.vive"

def Module.routines : Module → List Routine
  | .slices => Basic.all.map Routine.basic
  | .matching => Match.matching.map Routine.matching
  | .comparing => Match.comparing.map Routine.matching
  | .search => [.bound .lower,.bound .upper,.binary]

theorem Module.total : Routine.all = slices.routines ++ matching.routines ++ comparing.routines ++ search.routines := rfl

def declarations (p : Checked) (path : String) :=
  p.procs.filter fun q => q.decl.origin == path && !q.decl.isPrivate

/-- The original module’s complete public procedure names, in
    declaration order after family expansion, before specialization. -/
structure Inventory (m : Module) (c : Certificate files root) (path : String) : Prop where
  fetched : path ∈ files.texts.map Prod.fst
  names : (declarations c.source.input path).map (·.decl.sourceName) = m.routines.map Routine.name

def inventory? (m : Module) (c : Certificate files root) (path : String) : Option (PLift (Inventory m c path)) :=
  if h : path ∈ files.texts.map Prod.fst ∧
      (declarations c.source.input path).map (·.decl.sourceName) = m.routines.map Routine.name then some ⟨⟨h.1,h.2⟩⟩
  else none

theorem Inventory.original (a : Inventory m c path) (member : q ∈ declarations c.source.input path) :
    ∃ op ∈ m.routines, op.name = q.decl.sourceName := by
  have exists_ : q.decl.sourceName ∈ (declarations c.source.input path).map (·.decl.sourceName) :=
    List.mem_map.mpr ⟨q,member,rfl⟩
  rw [a.names] at exists_
  exact List.mem_map.mp exists_

theorem Inventory.specialized (a : Inventory m c path) (member : q ∈ declarations c.source.input path)
    (retained : worker ∈ c.source.selected.graph.procs) (named : worker.decl.sourceName = q.decl.sourceName) :
    ∃ op ∈ m.routines, op.name = q.decl.sourceName ∧ ∃ ty, worker.decl.args.map (·.ty) ∈ op.signatures c.source.input.records ty ∧
      op.contract c.source.input.records c.source.selected.graph worker ty := by
  obtain ⟨op,hit,same⟩ := a.original member
  exact ⟨op,hit,same,c.contract retained op (named.trans same.symm)⟩

end ViveProofs.Libraries.Slices
