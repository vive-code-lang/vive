-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Spelling

/-! A registered procedure uses the package linker’s key and the exact source spelling at its authored header. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Surface (Token)
open Vive.Surface.Frame (Callable)
open Vive.Source (Declaration Procedure)
open Grammar.Lexer (SingleLine)

def key (ids : Vive.Compiler.Package.PrivateNames) (issuer : String) (d : Declaration) (id : String) :=
  if d.isPrivate then ids[(issuer,d.sourceName?.getD id)]? else some id

def frameInfo (d : Declaration) (id : String) (c : Callable) :=
  Vive.Surface.Driver.frameSignatureInfo {} (Vive.Identifier.short (d.sourceName?.getD id)) c

def name (doc : Document) (d : Declaration) (id : String) (c : Callable) :=
  doc.frameName (Vive.Identifier.short (d.sourceName?.getD id)) c

set_option genInjectivity false in
structure Entry (ids : Vive.Compiler.Package.PrivateNames) (issuer : String) (doc : Document) (d : Declaration) (p : Procedure) (k : String) (s : Symbol) where
  ident : String
  signature : Callable
  checked : Callable.ofProcedure d.header p = .ok (ident,signature)
  identity : key ids issuer d ident = some k
  site : Token × Token
  location : doc.findProcedure (name doc d ident signature) d.header.number d.header.column = some site
  result : s = {doc.frameSymbol (name doc d ident signature) site
    (Vive.Identifier.short (d.sourceName?.getD ident)) (frameInfo d ident signature) with
      sharedBody := d.header.file != some issuer, worker? := if d.header.file != some issuer then some k else none}

theorem procedure_iff : Project.procedureSymbol ids issuer doc d p = some (k,s) ↔ Nonempty (Entry ids issuer doc d p k s) := by
  unfold Project.procedureSymbol
  constructor
  · intro h
    cases c : Callable.ofProcedure d.header p with
    | error e => simp [c,Except.toOption] at h
    | ok pair =>
      obtain ⟨ident,sig⟩ := pair
      rw [c] at h
      change (key ids issuer d ident).bind _ = some (k,s) at h
      obtain ⟨label,label_,h⟩ := Option.bind_eq_some.mp h
      change (doc.findProcedure (name doc d ident sig) d.header.number d.header.column).bind _ = some (k,s) at h
      obtain ⟨token,hit,res⟩ := Option.bind_eq_some.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj res)
      exact ⟨⟨_,_,c,label_,token,hit,rfl⟩⟩
  · rintro ⟨⟨id_,sig,checked,k_,t,found,rfl⟩⟩
    rw [checked]
    change (key ids issuer d id_).bind _ = _
    rw [k_]
    change (doc.findProcedure (name doc d id_ sig) d.header.number d.header.column).bind _ = _
    rw [found]
    rfl

theorem Entry.callName (e : Entry ids issuer doc d p k s) :
    s.target = Vive.Identifier.short (d.sourceName?.getD e.ident) :=
  (congrArg Symbol.target e.result).trans rfl

theorem Entry.target (e : Entry ids issuer doc d p k s) : s.location = some (doc.atSpan e.site) :=
  (congrArg Symbol.location e.result).trans rfl

theorem Entry.spelled (e : Entry ids issuer doc d p k s) (ready : doc = Document.parse doc.path doc.map.source)
    (positive : 0 < d.header.number) (one : SingleLine (name doc d e.ident e.signature).toList) :
    Navigation.Headers.Written doc.path doc.map.source d.header.number d.header.column (name doc d e.ident e.signature) e.site ∧
      ∃ first_ : Position.Spelling doc.map.source e.site.1, ∃ last_ : Position.Spelling doc.map.source e.site.2,
        s.location = some ⟨doc.uri,⟨first_.area.start,last_.area.end⟩⟩ := by
  have loc := e.location
  have word := Navigation.Headers.spelled (path := doc.path) (text := doc.map.source) positive one (by rw [←ready];exact loc)
  obtain ⟨first_,last_,range⟩ := word.range
  refine ⟨word,first_,last_,?_⟩
  rw [e.target,Document.atSpan,(congrArg (fun d_ : Document => d_.span e.site) ready).trans range]

end Projects.Globals

end ViveProofs.Diagnostics.Editor
