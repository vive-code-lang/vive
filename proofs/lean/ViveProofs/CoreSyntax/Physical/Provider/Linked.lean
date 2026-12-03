-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Typed
import ViveProofs.CoreSyntax.Linked.Source

/-! Link a trusted foreign header to its emitted worker across
    layout inference, retaining its typed contract. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Linked (Plan)
open Vive.Frontend (parseModule declarations Inputs)
open Vive.Source (Declaration)

theorem emitted (h : Plan ms files scope out) (unit : m ∈ ms) (mem : d ∈ m.declarations.toList)
    (tag : Head d.header.words) :
    ∃ f b, parseModule m = .ok f ∧ d.foreignBinding = .ok b ∧ ∃ p ∈ out.program.procs, Typed scope f d b p := by
  obtain ⟨f,read⟩ := (Linked.mapped _ _ h.sources).1 _ unit
  obtain ⟨item,hit⟩ := Linked.classified read mem
  obtain ⟨b,binding,rfl⟩ := (classify_iff tag).mp hit
  have select_ : Inputs.classify (m.file.getD "") d = .ok (.proc (pending f.path d b)) := by
    rwa [←(Linked.inventory read).1]
  obtain ⟨_,rs,other,exp,all⟩ := h.each unit mem select_
  cases Except.ok.inj (read.symm.trans other)
  have single : rs = [pending f.path d b] := (Except.ok.inj exp).symm
  obtain ⟨p,m,typed⟩ := all _ (single.symm ▸ List.mem_singleton_self _)
  exact ⟨f,b,read,binding,p,m,(typed_iff _).mp typed⟩

def Published (scope : Vive.Frontend.Vocabulary) (path : String) (d : Declaration) (p : Vive.Core.Proc) :=
  ∃ (after : Declaration) (f : Inputs) (b : Vive.Source.ForeignBinding), Layouts.SameDecl d after ∧ f.path = path ∧
    after.foreignBinding = .ok b ∧ Typed scope f after b p

theorem linked (h : declarations ms = .ok out) (unit : m ∈ ms) (mem : d ∈ m.declarations.toList)
    (tag : Head d.header.words) : ∃ scope p, p ∈ out.program.procs ∧ Published scope (m.file.getD "") d p := by
  obtain ⟨_,_,_,step,plan⟩ := Linked.declarations_iff.mp h
  obtain ⟨n,hit,same⟩ := (Layouts.resolve step).target unit
  obtain ⟨after,row,authored⟩ := same.decls.target mem
  obtain ⟨f,b,read,src,p,member,typed⟩ := emitted plan hit row (authored.header.symm ▸ tag)
  exact ⟨_,p,member,after,f,b,authored,by rw [(Linked.inventory read).1,same.file],src,typed⟩

end ViveProofs.CoreSyntax.Physical.Provider
