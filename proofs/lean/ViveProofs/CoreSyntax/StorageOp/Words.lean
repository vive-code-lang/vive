-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Operands
import ViveProofs.CoreSyntax.Header.Symbols
import ViveProofs.CoreSyntax.Physical.Word
import ViveProofs.Text.Signed
import ViveProofs.Text.Split

/-! Complete physical operands for typed instructions. A field
    path occupies one word with at least two identifier components.
    A layout extent selects the literal extent of one named layout. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Header (Name)

scoped instance names : Decidable (Name s) :=
  decidable_of_iff (Vive.Identifier.valid s true) (Grammar.Lexical.name_iff s true)

def OperandName (s : String) := Name s ∨ Grammar.Lexical.QuotedOperand s

instance : Decidable (OperandName s) := by unfold OperandName; infer_instance

theorem OperandName.excludes (h : OperandName s) (invalid : ¬ Grammar.Lexical.Subsequent c true)
    (tick : c ≠ '`') : c ∉ s.toList :=
  h.elim (·.excludes invalid) (·.excludes invalid tick)

def Path (s : String) :=
  let parts := s.splitOn "."
  2 ≤ parts.length ∧ OperandName (parts.headD "") ∧ ∀ n ∈ parts.tail, Name n

def Member (s : String) := match s.splitOn "." with
  | [base,field] => Header.Symbol base ∧ Name field
  | _ => False

def Extent (s : String) := Member s ∧ (s.splitOn ".").getLast? = some "extent"

def Negative (s : String) := s.startsWith "-" ∧ ∃ n, Text.Signed s n

def Unsigned (s : String) := ∃ n : UInt64, Physical.Numeral s n.toNat

def Place (s : String) := OperandName s ∨ Path s

def Word (s : String) := Place s ∨ Unsigned s

instance : Decidable (Path s) := by unfold Path; infer_instance
instance : Decidable (Member s) := by
  haveI (n : String) : Decidable (Header.Symbol n) := decidable_of_iff (Vive.SourceSlots.symbol n) Header.symbol_iff
  unfold Member; split <;> infer_instance
instance : Decidable (Extent s) := by unfold Extent; infer_instance

instance : Decidable (Negative s) := by
  apply decidable_of_iff (s.startsWith "-" ∧ (Vive.Core.decimalInt? s).isSome)
  simp only [Negative,Option.isSome_iff_exists,Text.decimalInt_iff]

instance : Decidable (Unsigned s) := by
  apply decidable_of_iff ((Vive.Core.wordLiteral? s).toOption.join.isSome)
  simp only [Unsigned,←Physical.word_iff]
  cases Vive.Core.wordLiteral? s with
  | error _ => simp [Except.toOption,Option.join]
  | ok x => cases x <;> simp [Except.toOption,Option.join]

instance : Decidable (Place s) := by unfold Place; infer_instance

instance : Decidable (Word s) := by unfold Word; infer_instance

theorem path_iff : Path s ↔ ∃ parts, Text.Delimited '.' s.toList parts ∧ 2 ≤ parts.length ∧ OperandName (parts.headD "") ∧ ∀ n ∈ parts.tail, Name n := by
  simp only [←Text.splitOn_iff,exists_eq_left',Path]
  rfl

theorem member_iff : Member s ↔ ∃ base field, s.splitOn "." = [base,field] ∧ Header.Symbol base ∧ Name field := by
  unfold Member
  generalize s.splitOn "." = xs
  cases xs with
  | nil => simp
  | cons a xs => cases xs with
    | nil => simp
    | cons b ys => cases ys <;> simp [and_assoc]

private theorem lower : Name "extent" := by
  unfold Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  dsimp; decide

theorem extent_iff : Extent s ↔ ∃ base, s.splitOn "." = [base,"extent"] ∧ Header.Symbol base := by
  rw [Extent,member_iff]
  constructor
  · rintro ⟨⟨a,b,e,name,_⟩,last⟩
    have h : b = "extent" := by simpa [e] using last
    exact ⟨_,h ▸ e,name⟩
  · rintro ⟨a,e,name⟩
    exact ⟨⟨_,_,e,name,lower⟩,by simp [e]⟩

end ViveProofs.CoreSyntax.StorageOp
