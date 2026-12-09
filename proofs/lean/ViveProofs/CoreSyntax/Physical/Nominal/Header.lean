-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Nominal
import ViveProofs.CoreSyntax.Physical.Nominal.Start
import ViveProofs.CoreSyntax.Physical.Nominal.Members
import ViveProofs.CoreSyntax.Types.Declaration

/-! Reading a classified nominal header determines the visibility
    and kind, generic name and untouched member words. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Frontend (RecordHeader RecordSource)
open Vive.Core (TypeExpr reservedTypeName)
open Header (bind_iff)

def TypeName (s : String) :=
  Header.Name s ∧ TypeExpr.builtinAtom s = none ∧
    s ∉ ["view","mutview","array","range","destinations","destination","cell","buffer","slots","compact","ref","slice","mutslice"]

theorem name_iff : RecordSource.typeName input = .ok name ↔ TypeName input ∧ input = name := by
  simp only [RecordSource.typeName,bind_iff,Header.identifier_iff]
  constructor
  · rintro ⟨s,⟨valid,rfl⟩,run⟩
    split at run
    · contradiction
    · rename_i no
      simp [reservedTypeName] at no
      exact ⟨⟨valid,no.1,by simpa using no.2⟩,Except.ok.inj run⟩
  · rintro ⟨⟨valid,atom,compound⟩,rfl⟩
    have no : reservedTypeName input = false := by simp [reservedTypeName,atom,compound]
    exact ⟨_,⟨valid,rfl⟩,by simp [no]; rfl⟩

def build (path : String) (ln : RecordHeader) (mods : Modifiers) (k : Kind) (n : String) (ps fs : List String) : RecordSource :=
  {location := ln.location, origin := path, name := n, params := ps, fields := fs,
   isPrivate := mods.isPrivate, isResource := k.word == "resource", isHostOwned := k.word == "opaque",
   isHostView := k.word == "host", isVariant := k.word == "variant", openCases := mods.expose, mobile := mods.movable,
   issuedIn := ln.issuedIn, emptyValue? := ln.emptyValue?}

def NameForm (raw n : String) (ps : List String) :=
  Types.Declaration raw ⟨n,ps,[],[],false⟩ ∧ TypeName n

def Shape (path : String) (ln : RecordHeader) (mods : Modifiers) (k : Kind) (tail : List String) (out : RecordSource) :=
  ∃ raw fs n ps, tail = raw :: fs ∧ NameForm raw n ps ∧ (k = .owned → ps = [] ∧ fs = []) ∧
    out = build path ln mods k n ps fs

def Source (path : String) (ln : RecordHeader) (out : RecordSource) :=
  ∃ m k rest, m.allowed k ∧ ln.words = m.text k rest ∧ Shape path ln m k rest out

private theorem owned (k : Kind) (ps fs : List String) :
    ¬ ((k.word == "opaque") && (!ps.isEmpty || !fs.isEmpty)) ↔ (k = .owned → ps = [] ∧ fs = []) := by
  cases k <;> simp [Kind.word]

theorem shape_iff {ln : RecordHeader} {m : Modifiers} (valid : m.allowed k) (text : ln.words = m.text k tail) :
    RecordSource.header path ln = .ok out ↔ Shape path ln m k tail out := by
  simp only [RecordSource.header,text,Modifiers.read valid,Modifiers.exposed]
  cases tail with
  | nil => simp [Shape,throw]
  | cons raw fs =>
    simp only [bind_iff,Prod.exists,Types.declaredName_iff,name_iff]
    constructor
    · rintro ⟨n,ps,name,_,⟨good,_⟩,done⟩
      split at done
      · contradiction
      · exact ⟨raw,fs,n,ps,rfl,⟨name,good⟩,(owned _ _ _).mp (by assumption),(Except.ok.inj done).symm⟩
    · rintro ⟨_,_,n,ps,eq,⟨name,good⟩,ok,rfl⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨n,ps,name,n,⟨good,rfl⟩,by rw [if_neg ((owned _ _ _).mpr ok)]; rfl⟩

theorem header_iff : Start ln.words ∧ RecordSource.header path ln = .ok out ↔ Source path ln out := by
  constructor
  · rintro ⟨⟨m,k,tail,v,text⟩,read⟩
    exact ⟨m,k,tail,v,text,(shape_iff v text).mp read⟩
  · rintro ⟨m,k,tail,v,text,h⟩
    exact ⟨⟨m,k,tail,v,text⟩,(shape_iff v text).mpr h⟩

end ViveProofs.CoreSyntax.Physical.Nominal
