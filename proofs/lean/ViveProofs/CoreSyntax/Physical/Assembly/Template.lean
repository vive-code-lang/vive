-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Assembly.Operands
import ViveProofs.Text.Cursor

/-! A named assembler operand has a percent marker, an optional
    alphabetic modifier and a bracketed name. Scanning immediately
    resumes after the closing bracket. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (scanOperands)
open Text (Suffix width)

inductive Marker : List Char → List Char → Prop
  | bare : Marker ('%'::'['::rest) rest
  | qualified (letter : c.isAlpha) : Marker ('%'::c::'['::rest) rest

def Skip (cs : List Char) := (∀ tail, cs ≠ '%'::'%'::tail) ∧ ¬∃ tail, Marker cs tail

inductive Template : List Char → List String → Prop
  | empty : Template [] []
  | skip (plain : Skip (c::cs)) (tail : Template cs names) : Template (c::cs) names
  | escape (tail : Template cs names) : Template ('%'::'%'::cs) names
  | named (mark : Marker cs (name ++ ']'::after)) (plain : ']' ∉ name) (tail : Template after names) :
      Template cs (String.mk name :: names)

theorem escaped (h : Suffix s i ('%'::'%'::xs)) :
    scanOperands s ⟨i⟩ none names = scanOperands s (s.next (s.next ⟨i⟩)) none names := by
  rw [scanOperands,dif_pos h.inside]
  dsimp only
  simp [h.char,h.next_tail.char,h.next_tail.inside]

theorem Marker.scan (m : Marker cs rest) (h : Suffix s i cs) :
    ∃ j, Suffix s j rest ∧ scanOperands s ⟨i⟩ none names = scanOperands s ⟨j⟩ (some ⟨j⟩) names := by
  cases m with
  | bare =>
    refine ⟨_,h.next_tail.next_tail,?_⟩
    rw [scanOperands,dif_pos h.inside]
    dsimp only
    simp [h.char,h.next_tail.char,h.next_tail.inside]
  | @qualified c _ letter =>
    have a : c ≠ '%' := by rintro rfl; contradiction
    have b : c ≠ '[' := by rintro rfl; contradiction
    refine ⟨_,h.next_tail.next_tail.next_tail,?_⟩
    rw [scanOperands,dif_pos h.inside]
    dsimp only
    simp [h.char,h.next_tail.char,h.next_tail.next_tail.char,h.next_tail.inside,a,b,letter]

theorem Skip.scan (skip : Skip (c::cs)) (h : Suffix s i (c::cs)) :
    scanOperands s ⟨i⟩ none names = scanOperands s (s.next ⟨i⟩) none names := by
  rw [scanOperands,dif_pos h.inside]
  dsimp only
  by_cases pc : c = '%'
  · subst c
    cases cs with
    | nil => simp [h.next_tail.empty]
    | cons d rest =>
      have a : d ≠ '%' := fun e => skip.1 rest (by rw [e])
      have b : d ≠ '[' := fun e => skip.2 ⟨rest,by rw [e];exact .bare⟩
      have no : ¬(d.isAlpha ∧ s.get (s.next (s.next ⟨i⟩)) = '[') := by
        rintro ⟨alpha,bracket⟩
        rw [h.next_tail.next_tail.get] at bracket
        cases rest with
        | nil => contradiction
        | cons f xs =>
          change f = '[' at bracket
          subst f
          exact skip.2 ⟨xs,.qualified alpha⟩
      simp [h.char,h.next_tail.char,h.next_tail.inside,a,b,no]
  · simp [h.char,pc]

private theorem until_close (name : List Char) (h : Suffix s i (name ++ rest)) (plain : ']' ∉ name) :
    scanOperands s ⟨i⟩ (some start) names = scanOperands s ⟨i+width name⟩ (some start) names := by
  induction name generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have ne : c ≠ ']' := by rintro rfl; exact plain (by simp)
    have tail : ']' ∉ cs := fun m => plain (List.mem_cons_of_mem _ m)
    rw [scanOperands,dif_pos h.inside]
    dsimp only
    simp only [String.next'_eq,String.get'_eq]
    rw [h.char,if_neg (by simp [ne]),ih h.next_tail tail,h.next]
    simp [Nat.add_assoc]

theorem read_name (h : Suffix s i (key ++ ']'::rest)) (plain : ']' ∉ key) :
    ∃ j, Suffix s j rest ∧ scanOperands s ⟨i⟩ (some ⟨i⟩) names = scanOperands s ⟨j⟩ none (String.mk key::names) := by
  have end_ := h.advance
  refine ⟨_,end_.next_tail,?_⟩
  rw [until_close key h plain,scanOperands,dif_pos end_.inside]
  dsimp only
  simp [end_.char,h.extract]

theorem unclosed (h : Suffix s i rest) (missing : ']' ∉ rest) : scanOperands s ⟨i⟩ (some ⟨i⟩) names = none := by
  have full : Suffix s i (rest++[]) := by simpa using h
  rw [until_close rest full missing,scanOperands,dif_neg (by rw [h.size];simp)]
  rfl

theorem Template.read (t : Template cs keys) (h : Suffix s i cs) :
    scanOperands s ⟨i⟩ none names = some (names.reverse ++ keys) := by
  induction t generalizing i names with
  | empty => rw [scanOperands,dif_neg (by rw [h.empty];simp)];simp
  | skip plain _ ih => rw [plain.scan h,ih h.next_tail]
  | escape _ ih => rw [escaped h,ih h.next_tail.next_tail]
  | named mark plain _ ih =>
    obtain ⟨_,rest,start⟩ := mark.scan (names := names) h
    obtain ⟨_,after,stop⟩ := read_name (names := names) rest plain
    rw [start,stop,ih after]
    simp [List.append_assoc]

end ViveProofs.CoreSyntax.Physical.Assembly
