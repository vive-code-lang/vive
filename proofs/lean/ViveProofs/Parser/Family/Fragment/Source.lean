-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Chain
import ViveProofs.Parser.Family.Pass.Origin

/-! A descent keeps the provider chosen by the caller's visible
    environment. Both the invocation and its definition have
    EBNF witnesses, and the child recovers a precise column map
    from the authored template in that provider. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment
open Vive.Source (Files)
open Grammar (Derives)
open Grammar.Lexical (vocabulary)
open Collection (Origin site)

theorem Edge.origin (h : Edge path fs a x) :
    x.child.origin.file = some x.use.family.file ∧ x.child.origin.number = x.use.family.firstLine+x.index := h.row.origin

def Invoked (g : Grammar.Rules) (path : String) (fs : DeclarationFamilies) (x : Hop) :=
  let p := file path x.caller
  ∃ ts, Scanned p x.caller.text x.caller.origin.number ts ∧ Whole (Declared.UseSpec fs true) p ts x.use ∧
    Derives g vocabulary (.ref "fragment-call") ts.toList.dropLast

theorem Edge.grammar (h : Edge path fs a x) (schema : Form.Schema g) : Invoked g path fs x :=
  Form.application_syntax schema (Declared.application_iff.mpr h.use.1)

def Authored (files : Files) (path text : String) (x : Hop) :=
  let d := x.use.family
  Scope.Resolved files path text x.use.name d ∧ d.statements ∧ ∃ src, (d.file,src) ∈ files.texts ∧
    Origin d.file src x.use.name d ∧ ∃ live : x.index < d.body.size, Output.Located src d.body[x.index] (site d x.index) x.child

theorem Edge.authored {files : Files} (loaded : files.availableFamilies = .ok inventory) (stored : (path,src) ∈ files.texts)
    (h : Pass.Document path src (files.importedFamilies inventory path) p lines es last codes) (edge : Edge path p.families a x) :
    Authored files path src x := by
  obtain ⟨hit,kind⟩ := edge.use.resolved
  have chosen := (h.elected loaded).mp hit
  obtain ⟨source,retained,origin⟩ := chosen.authored stored
  exact ⟨chosen,kind,source,retained,origin,edge.live,edge.row.located origin edge.live⟩

theorem Authored.grammar (h : Authored files path src x) (schema : Form.Schema g) :
    let d := x.use.family
    ∃ source lines ts name, (d.file,source) ∈ files.texts ∧ CoreSyntax.Comments.Input source lines ∧
      name.text = x.use.name ∧ Scanned d.file lines[d.firstLine-2]! (d.firstLine-1) ts ∧
      Whole (Declared.Signature true) d.file ts (name,d.parameters) ∧
      Derives g vocabulary (.ref "fragment-header") ts.toList.dropLast := by
  obtain ⟨_,tag,source,stored,origin,_⟩ := h
  obtain ⟨lines,ts,name,input,_,same,scan,sig,syntax_⟩ := origin.header schema
  rw [tag] at sig syntax_
  exact ⟨source,lines,ts,name,stored,input,same,scan,sig,syntax_⟩

theorem Chain.authored {files : Files} (loaded : files.availableFamilies = .ok inventory) (stored : (path,src) ∈ files.texts)
    (h : Pass.Document path src (files.importedFamilies inventory path) p lines es last codes)
    (chain : Chain path p.families a r hs leaf) (mem : x ∈ hs) : Authored files path src x := by
  obtain ⟨pre,after_,eq⟩ := List.append_of_mem mem
  exact (chain.item eq).authored loaded stored h

end Fragment

end ViveProofs.Parser.Family
