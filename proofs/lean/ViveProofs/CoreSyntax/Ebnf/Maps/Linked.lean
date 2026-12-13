-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Maps.Header
import ViveProofs.CoreSyntax.Physical.Maps.Linked

/-! Every linked header derives the maintained map production. -/
namespace ViveProofs.CoreSyntax.Ebnf.Maps
open Physical.Maps (Published start)
open Vive.Core (Proc)
open Vive.Source (Module)
open Vive.Frontend (declarations locatedLine)

def Program (g : Grammar.Rules) (ms : List Module) (workers : List Proc) :=
  ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ∀ hidden args, d.header.words = start hidden args →
    Request g (Vive.Source.sourceHeader d.header.words) ∧
    Published (m.file.getD "") (locatedLine (m.file.getD "") d.header).location hidden d.sourceName? args workers

theorem Rules.program (r : Rules g) (checked : declarations ms = .ok out) :
    Program g ms out.program.procs := by
  intro m here d row hidden args eq
  have all := Physical.Maps.linked checked m here d row hidden args eq
  refine ⟨r.request_iff.mp ⟨hidden,args,congrArg Vive.Source.sourceHeader eq,?_⟩,all⟩
  obtain ⟨hd,s,form,resolved,_⟩ := all
  exact ⟨hd,s,form,resolved⟩

end ViveProofs.CoreSyntax.Ebnf.Maps
