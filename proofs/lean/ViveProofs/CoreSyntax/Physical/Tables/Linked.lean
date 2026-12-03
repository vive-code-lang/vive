-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Tables.Source
import ViveProofs.CoreSyntax.Physical.Tables.Checked

/-! At successful frontend admission an authored literal table
    corresponds to its generated worker in the linked program. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Linked (Plan)
open Vive.Core (WordTable Proc)
open Vive.Source (Declaration)
open Vive.Frontend (parseModule declarations Inputs locatedLine)

def Typed (path : String) (d : Declaration) (p : Proc) :=
  ∃ name wd, HeaderForm d.header.words name wd ∧
    Declared name path (locatedLine path d.header).location d.isPrivate wd (body path d).toList p

theorem emitted (h : Plan ms files scope out) (unit : m ∈ ms) (mem : d ∈ m.declarations.toList)
    (tag : Head d.header.words) : ∃ p ∈ out.program.procs, Typed (m.file.getD "") d p := by
  let path := m.file.getD ""
  obtain ⟨f,read⟩ := (Linked.mapped _ _ h.sources).1 _ unit
  obtain ⟨item,hit⟩ := Linked.classified read mem
  rw [(Linked.inventory read).1] at hit
  obtain ⟨name,wd,form,rfl⟩ := (classify_iff tag).mp hit
  obtain ⟨g,group,src,expand,all⟩ := h.each unit mem hit
  have onlyOne : group = [pending path d name wd] := (Except.ok.inj expand).symm
  obtain ⟨p,there,syntax_⟩ := all _ (onlyOne.symm ▸ List.mem_singleton_self _)
  refine ⟨p,there,name,wd,form,(procedure_iff _).mp ?_⟩
  simpa [Linked.read,Vive.Frontend.procedure,pending,raw,(Linked.inventory src).1,path] using syntax_

theorem linked (h : declarations ms = .ok out) (unit : m ∈ ms) (mem : d ∈ m.declarations.toList)
    (raw : d.procedure = none) (tag : Head d.header.words) :
    ∃ p ∈ out.program.procs, Typed (m.file.getD "") d p := by
  obtain ⟨_,_,_,step,plan⟩ := Linked.declarations_iff.mp h
  obtain ⟨n,hit,same⟩ := (Layouts.resolve step).target unit
  obtain ⟨after,row,authored⟩ := same.decls.target mem
  rw [authored.unindexed raw] at row
  rw [← same.file]
  exact emitted plan hit row tag

end ViveProofs.CoreSyntax.Physical.Tables
