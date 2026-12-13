-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Maps.Header
import ViveProofs.CoreSyntax.Ebnf.Maps.Layouts
import ViveProofs.CoreSyntax.Physical.Maps.Linked

/-! Every original layout set and map header in a successfully
    elaborated module graph derives its maintained production.
    Each concrete specialization belongs to the resulting program. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Physical.Maps (Inventory Workers Published start)
open Vive.Core (LayoutSet Proc)
open Vive.Source (Module)
open Vive.Frontend (declarations locatedLine)
open Linked (RowKind)

theorem Rules.expand_iff (r : Rules g) (proper : Physical.Maps.Domains sets) :
    Vive.Core.Syntax.RawProc.expandMap sets ln hidden args = .ok out ↔
      Request g (Vive.Source.sourceHeader (start hidden args)) ∧ Physical.Maps.Expansion sets ln hidden args out := by
  rw [Physical.Maps.expand_iff]
  exact ⟨fun x => ⟨r.request_iff.mp ⟨hidden,args,rfl,x.shape proper⟩,x⟩,And.right⟩

structure Program (g : Grammar.Rules) (ms : List Module) (sets : List LayoutSet) (workers : List Proc) : Prop where
  inventory : Inventory ms sets
  definitions : Types.Each (fun ln s => Layouts g ln.words s) (ms.flatMap RowKind.layout.lines) sets
  requests : ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ∀ hidden args, d.header.words = start hidden args →
    Request g (Vive.Source.sourceHeader d.header.words) ∧ Published sets (m.file.getD "") (locatedLine (m.file.getD "") d.header).location hidden args workers

theorem Rules.program (r : Rules g) (checked : declarations ms = .ok out) :
    ∃ sets, Program g ms sets out.program.procs := by
  obtain ⟨sets,collected,workers⟩ := Physical.Maps.linked checked
  have source := collected.1.imp (fun _ _ _ decl => show Layouts g _ _ from ⟨decl,r.layouts decl⟩)
  refine ⟨sets,collected,source,?_⟩
  intro m here d row hidden args eq
  have all := workers m here d row hidden args eq
  exact ⟨r.request_iff.mp ⟨hidden,args,congrArg Vive.Source.sourceHeader eq,all.shape (Physical.Maps.Collected.proper collected)⟩,all⟩

end ViveProofs.CoreSyntax.Ebnf.Maps
