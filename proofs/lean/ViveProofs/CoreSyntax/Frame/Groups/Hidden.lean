-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts.Groups
import ViveProofs.CoreSyntax.Frame.Exit
import ViveProofs.CoreSyntax.Unicode.Sentence
import ViveProofs.Grammar.Lexer.Quotes

/-! The physical lexer cannot spell a hidden binding. An opening
    parenthesis always forms its own token. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Frontend.Layouts (hiddenName)

private theorem starts (fr name : String) : ∃ tail, (hiddenName fr name).toList = '(' :: 'p' :: tail := by
  unfold hiddenName
  simp only [String.toList,String.data_append]
  exact ⟨_,rfl⟩

theorem no_identifier (fr name : String) : ¬Header.Name (hiddenName fr name) := by
  intro valid
  have no := valid.excludes (c := '(') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  obtain ⟨_,e⟩ := starts fr name
  rw [e] at no
  exact no List.mem_cons_self

private theorem no_word {cs : List Char} (h : Unicode.Word {} src (c::cs) rest) : c ≠ '(' := by
  intro eq
  subst c
  cases h with | char no _ => exact no ⟨rfl,.inr ⟨rfl,.inr (.inl rfl)⟩⟩

private theorem excluded (h : Unicode.Sentence chars ws) (form : w.toList = '(' :: 'p' :: tail) : w ∉ ws := by
  induction h with
  | eof | comment => simp
  | gap _ _ ih => exact ih
  | left _ ih | right _ ih =>
    simp only [List.mem_cons,not_or]
    refine ⟨?_,ih⟩
    intro eq
    rw [eq] at form
    cases form
  | word raw _ ih =>
    simp only [List.mem_cons,not_or]
    refine ⟨?_,ih⟩
    intro eq
    rw [eq] at form
    exact no_word raw (List.cons.inj form).1

theorem lexical (h : Unicode.Sentence chars ws) (fr name : String) : hiddenName fr name ∉ ws := by
  obtain ⟨tail,form⟩ := starts fr name
  exact excluded h form

theorem lexical_key (h : Unicode.Sentence chars ws) (mem : w ∈ ws) (fr name : String) : fieldName w ≠ hiddenName fr name := by
  intro bad
  obtain ⟨tail,form⟩ := starts fr name
  have whole := List.takeWhile_append_dropWhile (l := w.toList) (p := (· != ':'))
  change (fieldName w).toList ++ _ = w.toList at whole
  rw [bad,form] at whole
  exact excluded h whole.symm mem

theorem unspellable (source fr name : String) : hiddenName fr name ∉ Vive.Source.tokens source :=
  lexical ((Unicode.tokens_iff source).mp rfl) fr name

open Grammar.Lexer (QuoteTail)

private theorem closes (pre rest : List Char) (open_ : Bool)
    (q : QuoteTail '`' open_ (pre ++ ' ' :: '`' :: rest)) : rest = [] := by
  induction pre generalizing open_ with
  | nil =>
    simp only [List.nil_append] at q
    cases q <;> rename_i tail <;> cases tail <;> simp_all
  | cons c cs ih =>
    simp only [List.cons_append] at q
    cases cs <;> cases q <;> exact ih _ (by assumption)

theorem unquotable (fr name : String) :
    ¬QuoteTail '`' false ((hiddenName fr name).toList ++ ['`']) := by
  intro h
  simp only [hiddenName, String.toList, String.data_append, List.append_assoc] at h
  have eq := closes "(private".toList _ false h
  simp at eq

private theorem splitName (valid : Header.Name f) (s : String) :
    (f ++ " " ++ s).splitOn " " = f :: s.splitOn " " := by
  apply (Text.splitOn_iff _ ' ').mpr
  have member : ' ' ∉ f.toList := valid.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  simpa using Text.Delimited.more member ((Text.splitOn_iff s ' ').mp rfl)

/-- Distinct named frames cannot share a private binding. -/
theorem hidden_same (left : Header.Name f) (right : Header.Name g)
    (same : hiddenName f a = hiddenName g b) : f = g ∧ a = b := by
  have inside : f ++ " " ++ a = g ++ " " ++ b := by
    apply String.ext
    have h := congrArg String.toList same
    simp [hiddenName,String.toList,←List.append_assoc] at h
    simpa [String.toList,List.append_assoc] using h
  have keys := congrArg (fun n : String => n.splitOn " ") inside
  dsimp only at keys
  rw [splitName left,splitName right] at keys
  obtain ⟨rfl,_⟩ := List.cons.inj keys
  refine ⟨rfl,String.ext ?_⟩
  have h := congrArg String.toList inside
  simpa [String.toList] using h

end ViveProofs.CoreSyntax.Schemas.Groups
