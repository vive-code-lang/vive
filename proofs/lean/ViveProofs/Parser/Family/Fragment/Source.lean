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

theorem Assigned.fragment (h : Assigned u pad j slot r) :
    r.origin.fragment = (site u.family slot u.keys).fragment := by
  cases h with
  | direct _ row => have eq := Assembly.Outcome.fragment row; exact eq
  | chosen _ _ _ row => obtain ⟨_,mapped⟩ := row.mapping; exact mapped.fragment

private theorem selected {p : Vive.Surface.Frame.FamilyAssembly.Pick u}
    (h : Staged.Emits p pad (.ok r)) (source : Origin path text key u.family) :
    Output.Located text u.family.body[p.slot.val] (site u.family p.slot.val u.keys) r := by
  obtain ⟨raw,hit,width,_⟩ := source.member p.slot.isLt
  obtain ⟨ps,mapped⟩ := h.mapping
  rw [getElem!_pos u.family.body p.slot.val p.slot.isLt] at mapped
  exact ⟨raw,ps,hit,width.symm,h.origin.2,h.origin.1,mapped⟩

theorem Assigned.located (h : Assigned u pad j slot r) (source : Origin path text key u.family) (live : slot < u.family.body.size) :
    Output.Located text u.family.body[slot] (site u.family slot u.keys) r := by
  cases h with
  | direct _ row => exact row.located source live
  | chosen _ _ _ row => exact selected row source

def Hop.issuing (x : Hop) : Vive.Surface.Frame.RowOrigin :=
  match (initializers x.use x.caller)[x.index]? with
  | some r => r.origin
  | none => site x.use.family x.slot x.use.keys

theorem Edge.origin (h : Edge path fs a x) :
    x.child.origin.file = x.issuing.file ∧ x.child.origin.number = x.issuing.number := by
  rcases h.row with found | ⟨empty,_,row⟩
  · simp [Hop.issuing,found]
  · rw [Hop.issuing,empty]; exact row.origin

theorem Edge.fragment (h : Edge path fs a x) :
    x.child.origin.fragment = x.issuing.fragment := by
  rcases h.row with found | ⟨empty,_,row⟩
  · simp [Hop.issuing,found]
  · rw [Hop.issuing,empty]; exact row.fragment

def Invoked (g : Grammar.Rules) (path : String) (fs : Context) (a : Active) (x : Hop) :=
  let p := file path x.caller
  ∃ ts raw, Scanned p x.caller.text x.caller.origin.number ts ∧
    Whole (Declared.Application (Declared.origin x.caller) fs.families true) p ts raw ∧
    x.use = scopedIn fs raw x.caller.origin.number a ∧ Derives g vocabulary (.ref "fragment-call") ts.toList.dropLast

theorem Edge.grammar (h : Edge path fs a x) (schema : Form.Schema g) : Invoked g path fs a x := by
  obtain ⟨raw,⟨ts,scan,t,parsed,stop⟩,eq⟩ := h.use.1
  exact ⟨ts,raw,scan,⟨t,parsed,stop⟩,eq,Form.whole (Form.invocation schema (Form.input scan) parsed) stop⟩

def Authored (files : Files) (path text : String) (x : Hop) :=
  let d := x.use.family
  Scope.Resolved files path text x.use.name d ∧ d.statements ∧ ∃ src, (d.file,src) ∈ files.texts ∧
    Origin d.file src x.use.name d ∧ ((initializers x.use x.caller)[x.index]? = some x.child ∨
      ∃ live : x.slot < d.body.size, Output.Located src d.body[x.slot] (site d x.slot x.use.keys) x.child)

theorem Edge.authored {files : Files} (loaded : files.availableFamilies = .ok inventory) (stored : (path,src) ∈ files.texts)
    (h : Pass.Document path src (files.importedFamilies inventory path) p lines es last codes) (edge : Edge path p a x) :
    Authored files path src x := by
  obtain ⟨hit,kind⟩ := edge.use.resolved
  have chosen := (h.elected loaded).mp hit
  obtain ⟨source,retained,origin⟩ := chosen.authored stored
  refine ⟨chosen,kind,source,retained,origin,?_⟩
  rcases edge.row with hit | ⟨_,live,row⟩
  · exact .inl hit
  · exact .inr ⟨live,row.located origin live⟩

theorem Authored.grammar (h : Authored files path src x) (schema : Form.Schema g) :
    let d := x.use.family
    ∃ source lines ts name written, (d.file,source) ∈ files.texts ∧ CoreSyntax.Comments.Input source lines ∧
      name.text = x.use.name ∧ Scanned d.file lines[d.firstLine-2]! (d.firstLine-1) ts ∧
      Whole (Declared.Definition true d.assembly) d.file ts (name,d.parameters,written) ∧
      d.locals? = Vive.Surface.Frame.FragmentLocals.resolve d.parameters d.body written ∧
      Derives g vocabulary (.ref "fragment-header") ts.toList.dropLast := by
  obtain ⟨_,tag,source,stored,origin,_⟩ := h
  obtain ⟨lines,ts,name,written,input,_,same,scan,sig,resolved,syntax_⟩ := origin.header schema
  rw [tag] at sig syntax_
  exact ⟨source,lines,ts,name,written,stored,input,same,scan,sig,resolved,syntax_⟩

theorem Chain.authored {files : Files} (loaded : files.availableFamilies = .ok inventory) (stored : (path,src) ∈ files.texts)
    (h : Pass.Document path src (files.importedFamilies inventory path) p lines es last codes)
    (chain : Chain path p a r hs leaf) (mem : x ∈ hs) : Authored files path src x := by
  obtain ⟨pre,after_,eq⟩ := List.append_of_mem mem
  exact (chain.item eq).authored loaded stored h

end Fragment

end ViveProofs.Parser.Family
