-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import ViveProofs.Codes.Lookup.Origin

/-! The lookup suffix removes exactly its own words. Both an
    ordinary vocabulary and a C-exported one keep their prefix. -/
namespace ViveProofs.Parser.Family
open Vive
open Vive.Surface.Frame.CodeLookup
open Vive.Core.Result (bind_ok)
open Grammar.Lexical (Name)
namespace Lookup

def Prepared (header : List String) (r : Request) :=
  header = r.plain ++ ["lookup",r.operation] ++ Codes.Lookup.suffix r.field ∧ Name r.operation

theorem request_iff : request path number header = .ok r ↔ Prepared header r := by
  constructor
  · unfold request
    intro h
    split at h <;> simp only [pure_bind] at h
    · rename_i col op rest words
      split at h
      · rename_i valid
        cases h
        refine ⟨?_,(Grammar.Lexical.name_iff op).mp valid⟩
        simpa [Codes.Lookup.suffix] using congrArg List.reverse words
      · contradiction
    · rename_i op rest words
      split at h
      · rename_i valid
        cases h
        refine ⟨?_,(Grammar.Lexical.name_iff op).mp valid⟩
        simpa [Codes.Lookup.suffix] using congrArg List.reverse words
      · contradiction
    · contradiction
  · rcases r with ⟨xs,op,f⟩
    rintro ⟨rfl,valid⟩
    have ok := (Grammar.Lexical.name_iff op).mpr valid
    cases f <;> simp [request,Codes.Lookup.suffix,ok,pure,Except.pure,bind,Except.bind]

def Vocabulary (r : Request) (group : String) :=
  r.plain = ["codes",group] ∨ ∃ sym, r.plain = ["codes",group,"c",sym]

theorem header_iff : (∃ r, request path number xs = .ok r ∧ Vocabulary r group ∧
    r.operation = op ∧ r.field = field) ↔ Codes.Lookup.header? xs = some (group,op,field) ∧ Name op := by
  simp only [request_iff,Codes.Lookup.header_iff]
  constructor
  · rintro ⟨r,⟨words,valid⟩,v,rfl,rfl⟩
    refine ⟨?_,valid⟩
    rcases v with h|⟨sym,h⟩ <;> rw [h] at words
    · exact .inl words
    · exact .inr ⟨sym,words⟩
  · rintro ⟨(words|⟨sym,words⟩),ok⟩
    · exact ⟨⟨["codes",group],op,field⟩,⟨words,ok⟩,.inl rfl,rfl,rfl⟩
    · exact ⟨⟨["codes",group,"c",sym],op,field⟩,⟨words,ok⟩,.inr ⟨sym,rfl⟩,rfl,rfl⟩

theorem Prepared.selector (h : Prepared xs r) (head : Codes.Lookup.header? xs = some (g,op,f)) :
    r.operation = op ∧ r.field = f := by
  have read := (request_iff (path:="") (number:=0)).mpr h
  rcases Codes.Lookup.header_iff.mp head with rfl|⟨_,rfl⟩ <;> cases f
  all_goals
    simp [request,Codes.Lookup.suffix,bind,Except.bind,pure,Except.pure] at read
    split at read <;> try contradiction
    cases read
    exact ⟨rfl,rfl⟩

end Lookup

end ViveProofs.Parser.Family
