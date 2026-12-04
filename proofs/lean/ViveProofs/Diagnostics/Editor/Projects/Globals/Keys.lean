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

def key (ids : Project.PrivateNames) (d : Declaration) (id : String) :=
  if d.isPrivate then ids[(d.header.file.getD "",d.sourceName?.getD id)]? else some id

def name (d : Declaration) (id : String) := Project.short (d.sourceName?.getD id)

def header (doc : Document) (ts : Token × Token) (n : String) (c : Callable) : Symbol :=
  (doc.symbolAt n ts .function "").signature (Vive.Surface.Driver.frameSignatureInfo {} n c)

set_option genInjectivity false in
structure Entry (ids : Project.PrivateNames) (doc : Document) (d : Declaration) (p : Procedure) (k : String) (s : Symbol) where
  ident : String
  signature : Callable
  checked : Callable.ofProcedure d.header p = .ok (ident,signature)
  identity : key ids d ident = some k
  site : Token × Token
  location : doc.findProcedure (name d ident) d.header.number d.header.column = some site
  result : s = header doc site (name d ident) signature

theorem procedure_iff : Project.procedureSymbol ids doc d p = some (k,s) ↔ Nonempty (Entry ids doc d p k s) := by
  unfold Project.procedureSymbol
  constructor
  · intro h
    cases c : Callable.ofProcedure d.header p with
    | error e => simp [c,Except.toOption] at h
    | ok pair =>
      obtain ⟨ident,sig⟩ := pair
      rw [c] at h
      change (key ids d ident).bind _ = some (k,s) at h
      obtain ⟨label,label_,h⟩ := Option.bind_eq_some.mp h
      change (doc.findProcedure (name d ident) d.header.number d.header.column).bind _ = some (k,s) at h
      obtain ⟨token,hit,res⟩ := Option.bind_eq_some.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj res)
      exact ⟨⟨_,_,c,label_,token,hit,rfl⟩⟩
  · rintro ⟨⟨id_,sig,checked,k_,t,found,rfl⟩⟩
    rw [checked]
    change (key ids d id_).bind _ = _
    rw [k_]
    change (doc.findProcedure (name d id_) d.header.number d.header.column).bind _ = _
    rw [found]
    rfl

theorem Entry.target (e : Entry ids doc d p k s) : s.location = some (doc.atSpan e.site) :=
  (congrArg Symbol.location e.result).trans rfl

theorem Entry.spelled (e : Entry ids doc d p k s) (ready : doc = Document.parse doc.path doc.map.source)
    (positive : 0 < d.header.number) (one : SingleLine (name d e.ident).toList) :
    Navigation.Headers.Written doc.path doc.map.source d.header.number d.header.column (name d e.ident) e.site ∧
      ∃ first_ : Position.Spelling doc.map.source e.site.1, ∃ last_ : Position.Spelling doc.map.source e.site.2,
        s.location = some ⟨doc.uri,⟨first_.area.start,last_.area.end⟩⟩ := by
  have loc := e.location
  have word := Navigation.Headers.spelled (path := doc.path) (text := doc.map.source) positive one (by rw [←ready];exact loc)
  obtain ⟨first_,last_,range⟩ := word.range
  refine ⟨word,first_,last_,?_⟩
  rw [e.target,Document.atSpan,(congrArg (fun d_ : Document => d_.span e.site) ready).trans range]

end Projects.Globals

end ViveProofs.Diagnostics.Editor
