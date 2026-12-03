-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteFields
import ViveProofs.CoreSyntax.Physical.Word
import ViveProofs.CoreSyntax.Physical.Bytes.Layouts
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split

/-! A field occupies one physical word. Its three components use
    disjoint delimiters, so the encoding and offset are recovered
    from the original spelling. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteField ByteFields ByteLayout wordLiteral?)
open Header (Name)

theorem literal_iff : ByteFields.literal s = .ok w ↔ Numeral s w.toNat := by
  rw [←word_iff]
  unfold ByteFields.literal
  cases wordLiteral? s with
  | error e => simp [bind,Except.bind]
  | ok ws => cases ws <;> simp [bind,Except.bind,pure,Except.pure]

def Entry (s : String) (f : ByteField) :=
  Name f.name ∧ ∃ n, Numeral n f.offset.toNat ∧ s = f.name ++ ":" ++ f.layout.spelling ++ "@" ++ n

def Pair (s : String) (c : Char) (a b : String) :=
  s = a ++ String.singleton c ++ b ∧ c ∉ a.toList ∧ c ∉ b.toList

theorem pair_iff : s.splitOn (String.singleton c) = [a,b] ↔ Pair s c a b := by
  rw [Text.splitOn_two]
  unfold Pair
  refine and_congr ?_ Iff.rfl
  constructor
  · intro e; apply String.ext
    simpa [String.data_append,String.singleton] using e
  · rintro rfl
    simp [String.data_append,String.singleton]

def Components (s key : String) (layout : ByteLayout) (lit : String) :=
  ∃ body, s.splitOn ":" = [key,body] ∧ body.splitOn "@" = [layout.spelling,lit]

theorem spelling_iff (valid : Name key) (num : Numeral lit n) :
    Components s key layout lit ↔ s = key ++ ":" ++ layout.spelling ++ "@" ++ lit := by
  change (∃ body, s.splitOn (String.singleton ':') = [key,body] ∧
    body.splitOn (String.singleton '@') = [layout.spelling,lit]) ↔ _
  simp only [pair_iff]
  constructor
  · rintro ⟨_,⟨rfl,_,_⟩,rfl,_,_⟩
    simp only [String.append_assoc]; rfl
  · intro e
    have plain : ':' ∉ key.toList := valid.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
    have colon : ':' ∉ lit.toList := num.excludes (by unfold Alphabet Text.Digit; decide)
    have mark : '@' ∉ lit.toList := num.excludes (by unfold Alphabet Text.Digit; decide)
    obtain ⟨x,y⟩ := layout_plain layout
    refine ⟨layout.spelling ++ "@" ++ lit,⟨?_,plain,?_⟩,rfl,y,mark⟩
    · rw [e]; simp only [String.append_assoc]; rfl
    · change ':' ∉ (layout.spelling.toList ++ ['@']) ++ lit.toList
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,x,colon,false_or]
      decide

theorem Entry.parts (h : Entry s f) :
    ∃ lit, Components s f.name f.layout lit ∧ Numeral lit f.offset.toNat := by
  obtain ⟨name,lit,num,eq⟩ := h
  exact ⟨lit,(spelling_iff name num).mpr eq,num⟩

end ViveProofs.CoreSyntax.Physical.Bytes
