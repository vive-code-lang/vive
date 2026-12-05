-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Publication.Imports
import ViveProofs.CoreSyntax.Linked.Package

/-! Trace a published lexical worker to a particular declaration of a
    submitted module. Imported vocabulary can contribute types, while
    each worker's ownership and header position come from local source. -/
namespace ViveProofs.Packages.Publication.Naming
open Vive.Core
open Vive.Source (Module Declaration)
open Vive.Frontend (Vocabulary locatedLine)
open Vive.Compiler.Package (admit admitSources)
open CoreSyntax
open Diagnostics.Editor (Returned)

structure Author (modules : List Module) (scope : Vocabulary) (output : Proc) where
  unit : Module
  localUnit : unit ∈ modules
  declaration : Declaration
  member : declaration ∈ unit.declarations.toList
  worker : Proc
  source : Linked.LocalWorker scope unit declaration worker
  public_ : worker.isPrivate = false
  position : site output = site worker

variable {q : Proc} (a : Author modules scope q)

theorem Author.header :
    Linked.WorkerHeader (a.unit.file.getD "") a.declaration {q with isPrivate := false} := by
  obtain ⟨tag,name,owner,pos,priv⟩ := a.source.header
  obtain ⟨spell,rest⟩ := Prod.mk.inj a.position
  obtain ⟨orig,rest⟩ := Prod.mk.inj rest
  obtain ⟨loc,_⟩ := Prod.mk.inj rest
  have named : CoreSyntax.Header.Name q.name := spell.symm ▸ name
  exact ⟨tag,named,orig.trans owner,loc.trans pos,a.public_.symm.trans priv⟩

def Issued (modules : List Module) (scope : Vocabulary) (hidden : Std.HashSet String) (q : Proc) :=
  Private q ∨ (Nonempty (Author modules scope q) ∧ q.isPrivate = hidden.contains q.name)

theorem Issued.visible (h : Issued ms scope hidden q) (pub : q.isPrivate = false) :
    Nonempty (Author ms scope q) ∧ hidden.contains q.name = false := by
  rcases h with priv | ⟨src,eq⟩
  · rw [priv.1] at pub; contradiction
  · exact ⟨src,eq.symm.trans pub⟩

theorem Issued.internal {hidden : Std.HashSet String} (h : Issued ms scope hidden q) :
    q.isPrivate ↔ '@' ∈ q.name.toList ∨ hidden.contains q.name := by
  rcases h with priv | ⟨⟨auth⟩,flag⟩
  · exact ⟨fun _ => .inl priv.2,fun _ => priv.1⟩
  have lex : CoreSyntax.Header.Name q.name := auth.header.name
  have unmarked : '@' ∉ q.name.toList := by
    apply CoreSyntax.Header.Name.excludes lex
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    decide
  rw [flag]
  exact ⟨Or.inr,fun h => h.resolve_left unmarked⟩

theorem local_image (ran : admit identity modules deps prev origins hidden refine_ edits symbols = .ok product) :
    ∃ scope, ∀ m ∈ product.image.members, Issued modules scope hidden m.signature := by
  obtain ⟨_,_,_,_,read,roles⟩ := published ran
  obtain ⟨plan⟩ := Linked.package read
  refine ⟨plan.scope,?_⟩
  intro m mem
  rcases (roles _ mem).1 with private_ | ⟨vis,_,q,member,pub,pos⟩
  · exact .inl private_
  obtain ⟨file,unit,decl,found,⟨worker⟩⟩ := plan.origin member
  exact .inr ⟨⟨⟨file,unit,decl,found,q,worker,pub,pos⟩⟩,vis⟩

/-- The IO path supplies the assembled Core modules and hidden set
    used for this admission, including any unsaved overlays. -/
theorem source_image (ran : Returned (admitSources req deps old overlay) s out t) :
    ∃ scope, ∀ m ∈ out.product.image.members,
      Issued out.modules scope (Loader.hidden out.sources) m.signature :=
  local_image (Loader.admitted_product ran)

end ViveProofs.Packages.Publication.Naming
