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

open Vive.SourceSlots (operandName protectedNames) in
theorem hidden_operand (frame key : String) : operandName (hiddenName frame key) = hiddenName frame key := by
  obtain ⟨cs,f⟩ := starts frame key
  have absent : protectedNames.lookup (hiddenName frame key) = none := by
    rw [List.lookup_eq_none_iff]
    simp only [protectedNames,List.mem_cons,List.not_mem_nil,or_false]
    intro kv m
    rw [bne_iff_ne]
    rcases m with rfl | rfl | rfl <;> dsimp only <;> intro e <;> rw [e] at f <;> cases f
  simp [operandName,absent]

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

private theorem inside (same : hiddenName f a = hiddenName g b) :
    f.toList ++ ' ' :: a.toList = g.toList ++ ' ' :: b.toList := by
  have h := congrArg String.toList same
  simp [hiddenName,String.toList,←List.append_assoc] at h
  simpa [String.toList,List.append_assoc] using h

private theorem splitSpace {x y l r : List Char} (left : ' ' ∉ x) (right : ' ' ∉ y)
    (h : x ++ ' ' :: l = y ++ ' ' :: r) : x = y ∧ l = r := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all
  | cons c cs ih =>
    cases y with
    | nil => exact (left (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm))).elim
    | cons d ds =>
      obtain ⟨rfl,same⟩ := List.cons.inj h
      obtain ⟨rfl,eq⟩ := ih (fun m => left (.tail _ m)) (fun m => right (.tail _ m)) same
      exact ⟨rfl,eq⟩

private theorem noSpace (h : Header.Name n) : ' ' ∉ n.toList :=
  h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

theorem hidden_same (left : Header.Name f) (right : Header.Name g)
    (same : hiddenName f a = hiddenName g b) : f = g ∧ a = b := by
  obtain ⟨u,v⟩ := splitSpace (noSpace left) (noSpace right) (inside same)
  exact ⟨String.ext u,String.ext v⟩

/-- The lookup keys can include characters unavailable in source names. -/
theorem hidden_keys (left : Header.Name a) (right : Header.Name b)
    (same : hiddenName f a = hiddenName g b) : f = g ∧ a = b := by
  have h := congrArg List.reverse (inside same)
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at h
  obtain ⟨u,v⟩ := splitSpace (mt List.mem_reverse.mp (noSpace left)) (mt List.mem_reverse.mp (noSpace right)) h
  exact ⟨String.ext (List.reverse_inj.mp v), String.ext (List.reverse_inj.mp u)⟩

end ViveProofs.CoreSyntax.Schemas.Groups
