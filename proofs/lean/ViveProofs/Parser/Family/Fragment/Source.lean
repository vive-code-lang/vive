-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Chain
import ViveProofs.Parser.Family.Pass.Origin

/-! A descent keeps the selected provider, including definitions
    reached through an alias. Both invocation and definition have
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

/-- Select the lexical keys and worker roles of the issuing row. -/
def rowSite (u : Use) (j slot : Nat) :=
  let selected := if u.family.assembly then (Staged.selection u).toOption.bind (·[j]?) else none
  let call := u.atLine slot
  let scope := selected.elim (call.keys,some call.bindings) Staged.emittedScope
  site u.family slot scope.1 scope.2

theorem Assigned.fragment (h : Assigned u pad j slot r) :
    r.origin.fragment = (rowSite u j slot).fragment := by
  cases h with
  | direct plain row =>
    rw [rowSite,if_neg plain]
    obtain ⟨_,_,mapped⟩ := Assembly.Issued.mapping row
    exact mapped.fragment
  | chosen asm_ schedule hit row =>
    simp only [rowSite,if_pos asm_,schedule,Except.toOption,Option.bind,hit,Option.elim]
    obtain ⟨_,mapped⟩ := row.mapping
    exact mapped.fragment

private theorem selected {p : Vive.Surface.Frame.FamilyAssembly.Pick u}
    (h : Staged.Emits p pad (.ok r)) (source : Origin path text key u.family) :
    Output.Located text u.family.body[p.slot.val] (Staged.emittedSite p) r := by
  obtain ⟨raw,hit,width,_⟩ := source.member p.slot.isLt
  obtain ⟨ps,mapped⟩ := h.mapping
  rw [getElem!_pos u.family.body p.slot.val p.slot.isLt] at mapped
  exact ⟨raw,ps,hit,width.symm,h.origin.2,h.origin.1,mapped⟩

theorem Assigned.located (h : Assigned u pad j slot r) (source : Origin path text key u.family) (live : slot < u.family.body.size) :
    Output.Located text u.family.body[slot] (rowSite u j slot) r := by
  cases h with
  | direct plain row => rw [rowSite,if_neg plain]; exact Output.NamedRow.located (use := u.atLine j) row source live
  | chosen asm_ schedule hit row =>
    simp only [rowSite,if_pos asm_,schedule,Except.toOption,Option.bind,hit,Option.elim]
    exact selected row source

/-- Issuing a row preserves its source text and every column mapping. -/
theorem locatedIn (h : Output.Located src text site_ row) (a : Active) :
    Output.Located src text site_ (issuedRow a row) := by
  obtain ⟨raw,ps,hit,width,line,file,m⟩ := h
  exact ⟨raw,ps,hit,width,line,file,m.fragment,m.source,m.output,m.column⟩

def Hop.issuing (x : Hop) : Vive.Surface.Frame.RowOrigin :=
  match (initializers x.use x.caller)[x.index]? with
  | some r => r.origin
  | none => rowSite x.use x.ordinal x.slot

theorem Edge.origin (h : Edge path fs a x) :
    x.child.origin.file = x.issuing.file ∧ x.child.origin.number = x.issuing.number := by
  rcases h.row with found | ⟨empty,_,_,_,row,change⟩
  · simp [Hop.issuing,found]
  · rw [Hop.issuing,empty,change.origin.1,change.origin.2.1]; exact row.origin

theorem Edge.fragment (h : Edge path fs a x) :
    x.child.origin.fragment = x.issuing.fragment := by
  rcases h.row with found | ⟨empty,_,_,_,row,change⟩
  · simp [Hop.issuing,found]
  · rw [Hop.issuing,empty,change.fragment]; exact row.fragment

def Invoked (g : Grammar.Rules) (path : String) (fs : Context) (a : Active) (x : Hop) :=
  ∃ ts raw, Scanned path x.caller.text x.caller.origin.number ts ∧
    Whole (Declared.Application (Declared.origin x.caller) fs.families true) path ts raw ∧
    x.use = scopedIn fs raw x.caller.origin.number a ∧
    Derives g vocabulary (.ref (Form.useName true)) ts.toList.dropLast

theorem Edge.grammar (h : Edge path fs a x) (schema : Form.Schema g) : Invoked g path fs a x := by
  obtain ⟨raw,⟨ts,scan,t,parsed,stop⟩,eq⟩ := h.use.1
  exact ⟨ts,raw,scan,⟨t,parsed,stop⟩,eq,Form.whole (Form.invocation schema parsed (Form.input scan).labels) stop⟩

def Authored (files : Files) (path text : String) (x : Hop) :=
  let d := x.use.family
  Scope.Invoked files path text x.use.name d ∧ d.statements ∧ ∃ src, (d.file,src) ∈ files.texts ∧
    (∃ key, Origin d.file src key d) ∧ ((initializers x.use x.caller)[x.index]? = some x.child ∨
      ∃ (live : x.slot < d.body.size), ∃ raw edits,
        Output.Located src d.body[x.slot] (rowSite x.use x.ordinal x.slot) raw ∧ Adapted raw x.child edits)

theorem Edge.authored {files : Files} (loaded : Scope.Imports files path deps) (stored : (path,src) ∈ files.texts)
    (h : Pass.Document path src deps p lines es last codes) (edge : Edge path p a x) :
    Authored files path src x := by
  obtain ⟨hit,kind⟩ := edge.use.resolved
  have chosen := Scope.invoked loaded h.scope hit
  obtain ⟨source,retained,key,origin⟩ := chosen.authored stored
  refine ⟨chosen,kind,source,retained,⟨key,origin⟩,?_⟩
  rcases edge.row with hit | ⟨_,live,raw,edits,row,change⟩
  · exact .inl hit
  · exact .inr ⟨live,_,edits,locatedIn (row.located origin live) _,change⟩

theorem Authored.grammar (h : Authored files path src x) (schema : Form.Schema g) :
    let d := x.use.family
    ∃ source lines ts name written, (d.file,source) ∈ files.texts ∧ CoreSyntax.Comments.Input source lines ∧
      Origin d.file source name.text d ∧ Scanned d.file (Collection.declarationText lines d) d.declarationSite.2.1 ts ∧
      Whole (Declared.Definition true d.assembly d.exported) d.file ts (name,d.parameters,written) ∧
      d.locals = Vive.Surface.Frame.FragmentLocals.resolve d.statements d.assembly d.parameters d.body written ∧
      Derives g vocabulary (.ref "fragment-header") ts.toList.dropLast := by
  obtain ⟨_,tag,source,stored,⟨key,origin⟩,_⟩ := h
  obtain ⟨lines,ts,name,written,input,_,same,scan,sig,resolved,syntax_⟩ := origin.header schema
  rw [tag] at sig syntax_
  exact ⟨source,lines,ts,name,written,stored,input,same.symm ▸ origin,scan,sig,resolved,syntax_⟩

theorem Chain.authored {files : Files} (loaded : Scope.Imports files path deps) (stored : (path,src) ∈ files.texts)
    (h : Pass.Document path src deps p lines es last codes)
    (chain : Chain path p a r hs leaf) (mem : x ∈ hs) : Authored files path src x := by
  obtain ⟨pre,after_,eq⟩ := List.append_of_mem mem
  exact (chain.item eq).authored loaded stored h

end Fragment

end ViveProofs.Parser.Family
