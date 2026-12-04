-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Plain
import ViveProofs.Effects.Link.Directory.Inventory

/-! A typed public root header resolves in its own lexical
    namespace. It retains its source identity across a
    successful link, including when other names forward. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open Inference.Persistence

def Complete (sig : Form) := (∀ p ∈ sig.params, p.2.isSome) ∧ sig.result.isSome

theorem complete_iff (f) : Complete (form f) ↔ Written.Explicit f := by
  simp [Complete,form,Written.Explicit,parameter]

theorem Complete.resolved (h : Written.Explicit f) : Complete (Link.Directory.expected g u f) := by
  rw [←complete_iff] at h
  unfold Link.Directory.expected
  split
  · refine ⟨?_,by simpa [Link.Directory.retype] using h.2⟩
    intro p mem
    obtain ⟨a,orig,rfl⟩ := List.mem_map.mp mem
    simpa [Link.Directory.param] using h.1 _ orig
  · exact h

def TerminalEntry (g : ModuleGraph) (n : String) (sig : Form) :=
  ∃ u d f, PublicFunction g u d f ∧ d.name.text = n ∧ Written.Explicit f ∧ Forward.Terminal f ∧ Link.Directory.expected g u f = sig

theorem selected_work (load : ModuleGraph.restore c docs = .ok graph) (run : linkGraph graph host = .ok linked)
    (src : PublicFunction graph u d f) :
    ∃ w ∈ Elaboration.workList linked.units, linked.publicNames[d.name.text]? = some w.decl.name.text ∧
      w.decl.isPublic ∧ Link.key graph u d = d.name.text ∧ Link.Origin graph u d f w.function := by
  have unique := (Parser.Capture.restore_provenance load).namesUnique
  have names := Link.restored_names load src.unit
  have only_ := names.unique unique src.unit src.member src.value
  have simple := (names.heading d src.member f src.value).1
  obtain ⟨r,fn,⟨m,mem,_,row⟩,here⟩ := Link.linked run src.unit src.member src.value only_
  have root_ : Visibility.PublicRoot graph d.name.text :=
    ⟨u,src.unit,d,src.member,by simp [Visibility.eligible,src.value,src.visible,src.root,Resolve.isType],
      d.name,by simp [Resolve.members,src.value],rfl⟩
  have lookup := (Visibility.root_iff run).mpr root_
  have label : r.name.text = d.name.text := by
    simp [here.name,Symbols.outputName,src.root,Symbols.canonical,Resolve.Names.canonical,(Symbols.avoids _ _).mpr simple.2]
  have hit : linked.publicNames[d.name.text]? = some r.name.text := by
    rw [label]
    simpa [Resolve.Names.canonical,(Symbols.avoids _ _).mpr simple.2,Symbols.root] using lookup
  have key : Link.key graph u d = d.name.text := by
    simp [Link.key,src.root,Symbols.canonical,Resolve.Names.canonical,(Symbols.avoids _ _).mpr simple.2]
  have ground_ : fn.typeParameters.isEmpty := by rw [here.origin.parameters]; exact src.concrete
  let w : Elaboration.Work := ⟨u.label,r,fn,m.statementHeads⟩
  exact ⟨w,(Generation.work_iff ..).mpr ⟨_,mem,r,row,fn,here.value,ground_,rfl⟩,hit,(here.root src.root).trans src.visible,key,here.origin⟩

theorem terminal_entry (load : ModuleGraph.restore c docs = .ok graph) (run : linkGraph graph host = .ok linked)
    (orig : TerminalEntry graph name spec) : Exposes linked name spec := by
  obtain ⟨u,d,f,src,rfl,explicit,direct,rfl⟩ := orig
  have unique := (Parser.Capture.restore_provenance load).namesUnique
  obtain ⟨w,mem,hit,_,_,origin⟩ := selected_work load run src
  obtain ⟨a,made,val⟩ := origin.renamed direct
  obtain ⟨_,value,h,_⟩ := Link.Directory.renamed unique src.unit src.value made
  cases DeclValue.function.inj (value.symm.trans val)
  have wrote : Written.Explicit w.function := by rw [←complete_iff,h]; exact Complete.resolved explicit
  exact ⟨w,mem,hit,wrote,h⟩

end ViveProofs.Effects.Api.Edits
