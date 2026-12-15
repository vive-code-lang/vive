-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Client
import ViveProofs.Diagnostics.Editor.Projects.Globals.Catalog
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Letters

/-! Definition targets in client replies originate in the actual package symbols and captured files. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Surface (Token)
open Lean (toJson)
open Navigation.Headers (Letters)

theorem Header.document {key : String} (h : Header a types issuer d doc key sym) :
    ∃ site : Token × Token, Letters sym.name site ∧ sym.location = some (doc.atSpan site) := by
  cases h with
  | procedure _ e =>
    refine ⟨e.site,?_,e.target⟩
    have id_ := congrArg Symbol.name e.result
    rw [id_]
    exact Navigation.Headers.letters e.location
  | @nominal n name _ _ =>
    let t := name.1
    refine ⟨(t,t),.several (tokens := [t]) rfl rfl ?_,rfl⟩
    simp [Parser.Operands.render,String.join,Vive.Surface.Frame.symbolText,Document.nominalSymbol,t]

theorem Registration.document {key : String} (h : Registration a docs key sym) :
    ∃ (k : String) (d : Document) (site : Token × Token), docs[k]? = some d ∧ Letters sym.name site ∧ sym.location = some (d.atSpan site) := by
  cases h with
  | physical_ _ _ read hdr => obtain ⟨t,origin⟩ := hdr.document;exact ⟨_,_,t,read,origin⟩

/-- The symbol's actual document was read with overlay precedence in
    the installed image, including when the old parsed document was
    reused after an identical read. -/
theorem installed {k : String} (b : Built producer img a) (found : img.symbols[k]? = some sym) :
    ∃ (key : String) (doc : Document) (site : Token × Token), img.docs[key]? = some doc ∧ Letters sym.name site ∧
      sym.location = some (doc.atSpan site) ∧ Nonempty (Read (request producer b.deps) a.paths b.files key doc) := by
  have src := catalog _ _ _ _ (b.catalog ▸ found)
  obtain ⟨key,d,t,seen,label,site⟩ := src.document
  exact ⟨_,_,_,seen,label,site,b.files_read.2 key d seen⟩

def Target {f : OpenFile} (o : Owner p f) (key : String) (loc : Lean.Lsp.Location) : Prop :=
  ∃ m ∈ o.image.unit.members, ∃ sym, Own f.index.doc o.image m.signature key sym ∧
    ∃ k doc site, o.image.docs[k]? = some doc ∧ Letters sym.name site ∧ loc = doc.atSpan site ∧
      Nonempty (Read (request o.publisher o.build.deps) o.source.paths o.build.files k doc)

theorem Owner.origin {f : OpenFile} (o : Owner p f) (hit : o.target k = some loc) : Target o k loc := by
  obtain ⟨sym,found,site⟩ := Option.bind_eq_some.mp hit
  obtain ⟨m,mem,own_⟩ := supplied found
  obtain ⟨key,doc,t,read,authored,place,captured⟩ := installed o.build own_.catalog
  exact ⟨m,mem,sym,own_,key,doc,t,read,authored,Option.some.inj (site.symm.trans place),captured⟩

theorem from_source (started : Reviewed initial_) (history : State.Transcript input out (State.fresh provider initial_) false u xs res v)
    (member : x ∈ xs) (msg : x.message = .request rid Navigation.method params)
    (who : Navigation.Requested x.server (toJson params) f pos) (ref : Reference f.index pos k) :
    ∃ run : Navigation.Issued f.index.doc.path f, ∀ (project : Project) (idx : Index), run.reviewer.project = some project →
      project.index? f.index.doc = some idx → idx.error = none → ∃ o : Owner project f,
        ∀ loc, o.target k = some loc → Target o k loc ∧ Returned (State.answer out rid (toJson loc)) x.received () x.sent := by
  obtain ⟨run,each⟩ := client started history member msg who ref
  refine ⟨run,?_⟩
  intro p idx active hit ok
  obtain ⟨o,scope⟩ := each p idx active hit ok
  exact ⟨o,fun _ put => ⟨o.origin put,scope _ put⟩⟩

end Projects.Globals

end ViveProofs.Diagnostics.Editor
