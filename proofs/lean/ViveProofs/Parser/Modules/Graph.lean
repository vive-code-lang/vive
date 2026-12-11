-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Modules.Parts
import ViveProofs.CoreSyntax.Preamble.Dispatch

/-! Source-level dispatch for module readers. The graph reader prefers
    the strict value stream when possible. A typed declaration head
    enables the companion unit and records its source module name.
    Explicit frame modules publish an empty value interface. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface (Token Cursor Site ParsedModule ModuleRole ModuleParts lexFrame readGraphUnit readModuleParts)
open Vive.Surface.Frame (Pending explicitModule typedHeads)
open Vive.Surface.Parser (valueTokens parseParts)
open Grammar.Lexer (ParserInput valueTokens_iff hasPlaceHead_iff)
open Frames (MixedInput)
open CoreSyntax.Preamble (Declared explicit_iff)
open Declarations (start except_bind_ok)

theorem Context.ofMixed (h : MixedInput path text ts) : Context (start path ts) :=
  ⟨Ordinary.ofMixed (Grammar.Lexer.lexMixed_ok_iff.mpr h) rfl,h.terminated⟩

theorem Context.ofInput (h : ParserInput path text enabled ts) : Context (start path ts) :=
  ⟨Declarations.source_ordinary h,Declarations.terminated h⟩

def interfaceOf (name : String) : ParsedModule :=
  {name := (Site.atPosition 1 1).token name,imports := #[],declarations := #[]}

inductive Parts (path text : String) (file : Option String) (role : ModuleRole) : ModuleParts → Prop
  | explicit_ (enabled : Declared true text.toList) (read : Frames.Document path text file name out) :
      Parts path text file role ⟨interfaceOf name,out⟩
  | paired (ordinary : ¬Declared true text.toList) (input : MixedInput path text ts)
      (read : Form true path role file (start path ts) m t) : Parts path text file role m

theorem readModuleParts_iff : readModuleParts path text file role = .ok m ↔ Parts path text file role m := by
  unfold readModuleParts
  constructor
  · split
    · rename_i yes
      rw [explicit_iff] at yes
      simp only [except_bind_ok,Prod.exists,pure,Except.pure,Except.ok.injEq,Frames.readModule_iff]
      rintro ⟨_,_,read,rfl⟩
      exact .explicit_ yes read
    · rename_i no
      rw [explicit_iff] at no
      simp only [pure_bind,except_bind_ok,lexFrame,Grammar.Lexer.lexMixed_ok_iff]
      rintro ⟨ts,input,read⟩
      obtain ⟨_,m⟩ := (parts_iff (Context.ofMixed input)).mp read
      exact .paired no input m
  · intro h
    cases h with
    | explicit_ yes read =>
      have enabled := (explicit_iff text).mpr yes
      simp only [if_pos enabled,except_bind_ok,Prod.exists,Frames.readModule_iff]
      exact ⟨_,_,read,rfl⟩
    | paired no input m =>
      have disabled := mt (explicit_iff text).mp no
      simp only [if_neg disabled,pure_bind,except_bind_ok,lexFrame,Grammar.Lexer.lexMixed_ok_iff]
      exact ⟨_,input,(parts_iff (Context.ofMixed input)).mpr ⟨_,m⟩⟩

def companion (enabled : Bool) (m : ModuleParts) :=
  if enabled then some {m.places with sourceModule := some m.values.name.text} else none

def Typed (ts : Array Token) (enabled : Bool) := enabled = true ↔ Grammar.Lexer.Fallback ts true

theorem typed_iff : Typed ts enabled ↔ typedHeads ts = enabled := by
  simp only [Typed,←hasPlaceHead_iff,typedHeads]
  cases enabled <;> simp

inductive Document (label text file : String) : ParsedModule → Option Pending → Prop
  | explicit_ (yes : Declared true text.toList) (read : Frames.Document label text (some file) name p) :
      Document label text file (interfaceOf name) (some p)
  | source (no : ¬Declared true text.toList) (input : ParserInput label text true ts) (kind : Typed ts on)
      (read : Form on label .source (some file) (start label ts) m t) :
      Document label text file m.values (companion on m)

theorem readGraphUnit_iff : readGraphUnit label text file = .ok (m,p) ↔ Document label text file m p := by
  unfold readGraphUnit Vive.Surface.readModuleFile
  simp only [show (Vive.Surface.ModuleRole.source == .source) = true from rfl,Bool.true_or,Bool.true_and,↓reduceIte]
  constructor
  · split
    · rename_i yes
      rw [explicit_iff] at yes
      simp only [except_bind_ok,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq,readModuleParts_iff]
      rintro ⟨_,parts,rfl,rfl⟩
      cases parts with
      | explicit_ _ h => exact .explicit_ yes h
      | paired no => contradiction
    · rename_i no
      rw [explicit_iff] at no
      simp only [pure_bind,except_bind_ok,valueTokens_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      rintro ⟨_,_,ts,input,parts,read,rfl,rfl⟩
      obtain ⟨t,result⟩ := (parts_iff (Context.ofInput input)).mp read
      exact .source no input (typed_iff.mpr rfl) result
  · intro h
    cases h with
    | explicit_ yes read =>
      have enabled := (explicit_iff text).mpr yes
      simp only [if_pos enabled,except_bind_ok,readModuleParts_iff]
      exact ⟨_,.explicit_ yes read,rfl⟩
    | source no input kind read =>
      cases typed_iff.mp kind
      have disabled := mt (explicit_iff text).mp no
      simp only [if_neg disabled,pure_bind,except_bind_ok,valueTokens_iff]
      exact ⟨_,input,_,(parts_iff (Context.ofInput input)).mpr ⟨_,read⟩,rfl⟩

theorem Document.unique (h : Document label text file m p) (k : Document label text file n q) :
    m = n ∧ p = q := Prod.mk.inj (Except.ok.inj ((readGraphUnit_iff.mpr h).symm.trans (readGraphUnit_iff.mpr k)))

theorem Document.distinct (h : Document label text file m p) : Declarations.Distinct m.declarations.toList := by
  cases h with
  | explicit_ => simp [interfaceOf,Declarations.Distinct,Declarations.declaredNames]
  | source _ _ _ read => exact read.distinct

theorem Document.member (h : Document label text file m p) (mem : d ∈ m.declarations) :
    ∃ ts u v, ParserInput label text true ts ∧ Span (start label ts) u ∧
      Declarations.Item Declarations.completeBodies label .source u d v := by
  cases h with
  | explicit_ => simp [interfaceOf] at mem
  | source _ input _ read =>
    obtain ⟨_,_,before,decl,_⟩ := read.member (Context.ofInput input) mem
    exact ⟨_,_,_,input,before,decl⟩

theorem Document.name (h : Document label text file m p) :
    ∃ u n v, PlainNames u ∧ Path u n v ∧ n.text = m.name.text := by
  cases h with
  | explicit_ _ read =>
    obtain ⟨ts,t,_,_,_,_,name,eq,_⟩ := read
    have names : PlainNames {path := label,tokens := ts} := Declarations.start_plain (path := label) (ts := ts)
    exact ⟨_,_,_,(names.span Frames.moduleStart_span).advance,name,eq⟩
  | source _ input _ read =>
    obtain ⟨_,head⟩ := read.header
    cases head with | named _ path => exact ⟨_,_,_,Declarations.start_plain.advance,path,rfl⟩

end ViveProofs.Parser.Modules
