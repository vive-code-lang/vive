-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Publication

/-! Each map survives linking at its declaration's source site. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (Proc)
open Vive.Source (Module)
open Vive.Frontend (locatedLine declarations)

def Workers (ms : List Module) (ps : List Proc) :=
  ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ∀ hidden args, d.header.words = start hidden args →
    Published (m.file.getD "") (locatedLine (m.file.getD "") d.header).location hidden d.sourceName? args ps

theorem linked (h : declarations ms = .ok out) : Workers ms out.program.procs := by
  obtain ⟨_,_,_,layout,compiled⟩ := Linked.declarations_iff.mp h
  intro m unit d mem hidden args start
  obtain ⟨after,present,same⟩ := (Layouts.resolve layout).target unit
  obtain ⟨row,there,retained⟩ := same.decls.target mem
  have result := emitted compiled present there (retained.header.symm ▸ start)
  rwa [same.file,retained.header,retained.names.1] at result

end ViveProofs.CoreSyntax.Physical.Maps
