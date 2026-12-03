-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Assembly.Operands

/-! A named assembler operand has a percent marker, an optional
    alphabetic modifier and a bracketed name. Scanning immediately
    resumes after the closing bracket. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (operands? name?)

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

theorem Marker.scan (m : Marker cs rest) : operands? cs = name? rest [] := by
  cases m with
  | bare => rw [operands?]
  | @qualified c rest letter =>
    have a : c ≠ '%' := by rintro rfl; contradiction
    have b : c ≠ '[' := by rintro rfl; contradiction
    simp [operands?,a,b,letter]

theorem Skip.scan (s : Skip (c::cs)) : operands? (c::cs) = operands? cs := by
  have plain : ∀ tail, c = '%' → cs = '%'::tail → False := by
    rintro tail rfl rfl; exact s.1 tail rfl
  have bracket : ∀ tail, c = '%' → cs = '['::tail → False := by
    rintro tail rfl rfl; exact s.2 ⟨_,.bare⟩
  by_cases tri : ∃ k tail, c = '%' ∧ cs = k::'['::tail
  · obtain ⟨k,tail,rfl,rfl⟩ := tri
    have non : ¬k.isAlpha := fun h => s.2 ⟨_,.qualified h⟩
    rw [Vive.Core.Assembly.operands?.eq_4,if_neg non]
    · intro eq; subst k; exact plain _ rfl rfl
    · intro eq; subst k; exact bracket _ rfl rfl
  · exact Vive.Core.Assembly.operands?.eq_5 _ _ plain bracket (fun k tail a b => tri ⟨k,tail,a,b⟩)

theorem read_name (name : List Char) (plain : ']' ∉ name) (acc : List Char) :
    name? (name ++ ']'::rest) acc = (operands? rest).map (String.mk (acc.reverse ++ name) :: ·) := by
  induction name generalizing acc with
  | nil =>
    rw [List.nil_append,List.append_nil,name?]
    cases operands? rest <;> rfl
  | cons c cs ih =>
    have ne : c ≠ ']' := by rintro rfl; exact plain (by simp)
    have tail : ']' ∉ cs := fun m => plain (List.mem_cons_of_mem _ m)
    simp [name?,ne,ih tail]

theorem Template.read (h : Template cs names) : operands? cs = some names := by
  induction h with
  | empty => rfl
  | skip plain _ ih => rw [plain.scan,ih]
  | escape _ ih => rw [operands?,ih]
  | named opener plain _ ih => rw [opener.scan,read_name _ plain,ih]; rfl

theorem name_parts {acc : List Char} (input : List Char) (h : name? input acc = some out) :
    ∃ text rest refs, input = text ++ ']'::rest ∧ ']' ∉ text ∧ operands? rest = some refs ∧
      out = String.mk (acc.reverse ++ text) :: refs := by
  induction input generalizing acc with
  | nil => cases h
  | cons c cs ih =>
    by_cases close : c = ']'
    · subst c
      simp [name?,Option.bind_eq_some] at h
      obtain ⟨_,hit,rfl⟩ := h
      exact ⟨[],_,_,rfl,by simp,hit,by simp⟩
    · simp [name?,close] at h
      obtain ⟨t,r,refs,rfl,plain,more,rfl⟩ := ih h
      exact ⟨c::t,r,refs,rfl,by simp [Ne.symm close,plain],more,by simp⟩

end ViveProofs.CoreSyntax.Physical.Assembly
