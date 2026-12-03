-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Members

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

/-- A C macro has a nonempty suffix in the public namespace. -/
def Macro (s : String) : Prop :=
  s.startsWith "VIVE_CODES_" ∧ 11 < s.length ∧ Grammar.Lexical.Name s ∧ (s.splitOn "__").length = 1

def Options (xs : List String) : Prop := xs = [] ∨ ∃ symbol, xs = ["c", symbol] ∧ Macro symbol

def Header (name : String) (options : List String) : Prop := Grammar.Lexical.Name name ∧ Options options

theorem header_iff : Codes.checkHeader line name options = .ok () ↔ Header name options := by
  unfold Header
  rw [← Grammar.Lexical.name_iff]
  by_cases valid : Vive.Identifier.valid name
  · simp only [Codes.checkHeader,valid,↓reduceIte,pure_bind,true_and]
    split
    · simp [Options,pure,Except.pure]
    · simp [Options,Macro,← Grammar.Lexical.name_iff,Vive.Source.Line.problem,and_assoc, pure, Except.pure]
    · rename_i nonempty invalid
      simp only [Options, Vive.Source.Line.problem]
      constructor
      · intro bad; contradiction
      · rintro (empty | ⟨macroName,eq,_⟩)
        · contradiction
        · exact (invalid _ eq).elim
  · simp [Codes.checkHeader,valid,Vive.Source.Line.problem,bind,Except.bind]

/-- The ordinary header after optional lookup generation. -/
def Declared (name : String) (options : List String) (xs : List String) : Prop :=
  Header name options ∧ Legal xs ∧ xs ≠ []

theorem added {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: name :: opts)
    (ok : Codes.add prior d = .ok out) :
    Declared name opts (names d.body) ∧ ∃ map, Indexed map (names d.body) ∧ out = {prior with direct := prior.direct.insert name map} := by
  simp only [Codes.add,head] at ok
  obtain ⟨_,check,rest⟩ := bind_ok ok
  obtain ⟨values,all,last⟩ := bind_ok rest
  have mapped : Indexed values (names d.body) := (body ..).sound Indexed.empty all
  by_cases empty : names d.body = []
  · simp [Std.HashMap.isEmpty_eq_size_eq_zero,mapped.size,empty] at last
    contradiction
  refine ⟨⟨header_iff.mp check, mapped.legal, empty⟩, values,mapped,?_⟩
  simp [Std.HashMap.isEmpty_eq_size_eq_zero,mapped.size,empty] at last
  exact (Except.ok.inj last).symm

theorem add_iff {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: name :: opts) :
    (Codes.add prior d).isOk ↔ Declared name opts (names d.body) := by
  constructor
  · intro ok
    cases result : Codes.add prior d with
    | error e => rw [result] at ok; contradiction
    | ok out => exact (added head result).1
  · rintro ⟨header,legal,filled⟩
    obtain ⟨map,loaded⟩ := (body name d.body).complete Indexed.empty legal
    have shape : Indexed map (names d.body) := (body name d.body).sound Indexed.empty loaded
    simp [Codes.add,head,header_iff.mpr header,loaded,Std.HashMap.isEmpty_eq_size_eq_zero,
      shape.size,filled,bind,Except.bind]
    rfl

def lookup (codes : Codes) (family member : String) :=
  (codes.direct[family]? <|> codes.indirect.bind (· family)).bind (·[member]?)

theorem ordinal {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: family :: opts)
    (ok : Codes.add prior d = .ok out) (k : String) (n : Nat) :
    lookup out family k = some n ↔ (names d.body)[n]? = some k := by
  obtain ⟨_,v,indexed,rfl⟩ := added head ok
  simpa [lookup] using indexed.ordinal k n

theorem compatibility {d d' : Vive.Source.Declaration}
    (head : d.header.words = "codes" :: family :: opts) (head' : d'.header.words = "codes" :: family :: opts')
    (old : Codes.add pre d = .ok a) (new : Codes.add pre' d' = .ok b)
    (longer : names d'.body = names d.body ++ more) {k : String}
    (hit : lookup a family k = some n) :
    lookup b family k = some n := by
  obtain ⟨_,x,first,rfl⟩ := added head old
  obtain ⟨_,y,next,rfl⟩ := added head' new
  rw [longer] at next
  simp [lookup] at hit ⊢
  exact first.compatible next hit

end ViveProofs.Codes
